'use strict';
const http=require('node:http'),fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const PORT=Number(process.env.PORT||3000),PASSWORD=process.env.HOST_PASSWORD;
if(!PASSWORD||PASSWORD.length<8){console.error('Set HOST_PASSWORD (8 or more characters).');process.exit(1);}
const DB=process.env.DATA_FILE||path.join(__dirname,'data','arena.json');
const SUPA=process.env.SUPABASE_URL, SKEY=process.env.SUPABASE_SERVICE_ROLE_KEY;
const persistent=!!(SUPA&&SKEY), table='arena_live_state';
const hostToken=crypto.createHmac('sha256',PASSWORD).update('arena-host-v8').digest('hex');
const blank=()=>({host:null,id:null,viewers:{},votes:{},rankOpen:false,rankClosed:false,active:null,locked:{},revision:0,predSeq:0});
let db=blank(), queue=Promise.resolve(), dirty=false;
const equal=(a,b)=>{a=Buffer.from(String(a||''));b=Buffer.from(String(b||''));return a.length===b.length&&crypto.timingSafeEqual(a,b);};
const token=()=>crypto.randomBytes(24).toString('hex');
function fail(status,message){throw Object.assign(new Error(message),{status});}
function saveLocal(){fs.mkdirSync(path.dirname(DB),{recursive:true});fs.writeFileSync(DB+'.tmp',JSON.stringify(db),{mode:0o600});fs.renameSync(DB+'.tmp',DB);}
async function remote(method,body){const r=await fetch(`${SUPA.replace(/\/$/,'')}/rest/v1/${table}${method==='GET'?'?id=eq.main&select=payload':''}`,{method,headers:{apikey:SKEY,Authorization:'Bearer '+SKEY,'Content-Type':'application/json',Prefer:'resolution=merge-duplicates,return=minimal'},body:body?JSON.stringify(body):undefined,signal:AbortSignal.timeout(10000)});if(!r.ok)throw Error('Database error '+r.status);return method==='GET'?r.json():null;}
async function persist(){if(persistent)await remote('POST',{id:'main',payload:db});else saveLocal();}
async function init(){if(persistent){const rows=await remote('GET');if(rows[0]?.payload)db=rows[0].payload;}else if(fs.existsSync(DB))db=JSON.parse(fs.readFileSync(DB,'utf8'));}
function transact(fn){const result=queue.then(async()=>{const old=structuredClone(db);try{const data=fn();db.revision++;await persist();return data;}catch(e){db=old;throw e;}});queue=result.catch(()=>{});return result;}
function project(s){const t=s?.tournament;if(!t)return {id:null,names:[],matches:[],active:null,ranks:[],bans:[],phase:'registration'};
 const by=new Map(),matches=[];const add=(m,round,placement=false)=>{const players=m.src.map(x=>Number.isInteger(x.p)?x.p:by.get(x.m)?.winner??null);const score=[m.games.filter(x=>x===0).length,m.games.filter(x=>x===1).length];const winner=m.bye?players[0]:score[0]===2?players[0]:score[1]===2?players[1]:null;const x={id:m.id,key:m.voteId||`${m.id}:${players.join('-')}`,number:m.number,round,players,score,winner,bye:!!m.bye,maps:m.maps,mode:m.mode,placement};by.set(m.id,x);matches.push(x);return x;};
 for(const [i,r] of t.rounds.entries())for(const m of r.matches)add(m,r.entrants===2?'결승':`ROUND ${i+1}`);
 for(const m of t.placement?.matches||[])add(m,m.number==='P03'?'3·4위 결정전':'순위 예선',true);
 const final=t.rounds.at(-1)?.entrants===2?by.get(t.rounds.at(-1).matches[0].id):null;
 let ranks=[];if(final?.winner!=null){ranks=[final.winner,final.players.find(p=>p!==final.winner)];if(t.names.length===3){ranks.push(t.names.findIndex((_,i)=>!ranks.includes(i)));}else if(t.names.length>=4){const bronze=matches.find(m=>m.number==='P03');if(bronze?.winner!=null)ranks.push(bronze.winner,bronze.players.find(p=>p!==bronze.winner));}}
 const active=s.screen==='focus'?by.get(s.selected)||null:null;
 return {id:t.onlineId,names:t.names,matches:matches.filter(x=>!x.bye&&x.players.every(Number.isInteger)),active:active&&!active.bye?active.key:null,ranks,bans:s.banIds||[],phase:s.screen};}
function validateState(s){if(!s||typeof s!=='object'||!['registration','banPicker','roundDraw','overview','focus'].includes(s.screen))fail(400,'잘못된 대회 상태');const t=s.tournament;if(t){if(typeof t.onlineId!=='string'||!Array.isArray(t.names)||t.names.length<2||t.names.length>128||t.names.some(x=>typeof x!=='string'||x.length>50)||!Array.isArray(t.rounds)||t.rounds.length>7)fail(400,'잘못된 참가자 또는 대진');try{project(s);}catch{fail(400,'잘못된 경기 데이터');}}}
function updateHost(s){validateState(s);const p=project(s);if(p.id!==db.id){db={...blank(),host:s,id:p.id,revision:db.revision,rankOpen:!!p.id};}else db.host=s;
 if(p.matches.some(m=>m.score.some(Boolean))){db.rankOpen=false;db.rankClosed=true;}
 if(db.active!==p.active)db.active=null;
 const current=p.matches.find(m=>m.key===p.active);
 if(current&&(current.winner!==null||current.score.some(Boolean))){db.locked[current.key]=true;db.active=null;}
 // Invalidated matches never reuse vote IDs; votes for removed matches are not counted.
 return {ok:true};}
function counts(key){const values=Object.values(db.votes[key]||{});return [values.filter(x=>x===0).length,values.filter(x=>x===1).length];}
function rankScore(v,p){return (v.prediction||[]).reduce((sum,x,i)=>sum+(p.ranks[i]===x?[2,2,3,3][i]:0),0);}
function publicData(viewerToken,host=false){const p=project(db.host),viewer=viewerToken&&db.viewers[viewerToken];const active=p.matches.find(m=>m.key===p.active)||null, complete=p.names.length>0&&p.ranks.length===Math.min(4,p.names.length);
 const leaders=complete?Object.values(db.viewers).filter(v=>v.prediction).map(v=>({nickname:v.nickname,points:rankScore(v,p),at:v.predAt,seq:v.predSeq||v.seq})).sort((a,b)=>b.points-a.points||a.at-b.at||a.seq-b.seq):[];
 const outcomes=viewer?p.matches.filter(m=>m.winner!==null&&Object.hasOwn(db.votes[m.key]||{},viewerToken)).map(m=>({key:m.key,number:m.number,players:m.players.map(i=>p.names[i]),winner:p.names[m.winner],picked:p.names[m.players[db.votes[m.key][viewerToken]]],success:m.players[db.votes[m.key][viewerToken]]===m.winner})):[];
 return {revision:db.revision,id:p.id,names:p.names,phase:p.phase,viewerCount:Object.keys(db.viewers).length,rankOpen:db.rankOpen&&!db.rankClosed,predictionCount:Object.values(db.viewers).filter(v=>v.prediction).length,rankClosed:db.rankClosed,active:active?{...active,counts:counts(active.key),open:db.active===active.key&&!db.locked[active.key],locked:!!db.locked[active.key],myVote:viewer?(db.votes[active.key]?.[viewerToken]??null):null}:null,ranks:p.ranks,complete,leader:leaders[0]?{nickname:leaders[0].nickname,points:leaders[0].points}:null,me:viewer?{nickname:viewer.nickname,prediction:viewer.prediction||null,points:complete?rankScore(viewer,p):null,outcomes}:null,...(host?{hostState:db.host}: {})};}
function auth(req){return equal(req.headers.authorization,'Bearer '+hostToken);}
function requireHost(req){if(!auth(req))fail(401,'주최자 인증이 필요합니다.');}
function viewerAuth(req){const t=String(req.headers.authorization||'').replace(/^Bearer /,'');if(!db.viewers[t])fail(401,'닉네임으로 다시 입장해 주세요.');return t;}
async function read(req){let total=0,parts=[];for await(const chunk of req){total+=chunk.length;if(total>1_000_000)fail(413,'요청이 너무 큽니다.');parts.push(chunk);}try{return JSON.parse(Buffer.concat(parts).toString()||'{}');}catch{fail(400,'잘못된 요청');}}
const send=(res,status,data)=>{res.writeHead(status,{'Content-Type':'application/json; charset=utf-8','Cache-Control':'no-store','X-Content-Type-Options':'nosniff'});res.end(JSON.stringify(data));};
const staticFiles={'/':'index.html','/watch':'index.html','/host':'host.html','/host.js':'host.js','/watch.js':'watch.js','/watch.css':'watch.css'};
const files=Object.fromEntries(Object.entries(staticFiles).map(([url,name])=>[url,{data:fs.readFileSync(path.join(__dirname,'public',name)),type:name.endsWith('.js')?'text/javascript':name.endsWith('.css')?'text/css':'text/html'}]));
const attempts=new Map();function limitLogin(req){const key=req.socket.remoteAddress+'|'+String(req.headers['x-forwarded-for']||'').split(',')[0],now=Date.now();const a=attempts.get(key)||{n:0,until:now+60000};if(a.until<now){a.n=0;a.until=now+60000;}if(++a.n>12)fail(429,'잠시 후 다시 시도해 주세요.');attempts.set(key,a);if(attempts.size>1000)for(const [k,v] of attempts)if(v.until<now)attempts.delete(k);}
const server=http.createServer(async(req,res)=>{try{const u=new URL(req.url,'http://localhost'),url=u.pathname,method=req.method;
 if(method==='GET'&&files[url]){const f=files[url];res.writeHead(200,{'Content-Type':f.type+'; charset=utf-8','Cache-Control':'no-cache','X-Content-Type-Options':'nosniff','Referrer-Policy':'no-referrer'});return res.end(f.data);}
 if(method==='GET'&&url==='/health')return send(res,200,{ok:true});
 if(method==='GET'&&url==='/api/state'){await queue;const t=String(req.headers.authorization||'').replace(/^Bearer /,'');return send(res,200,publicData(t));}
 if(method==='GET'&&url==='/api/host'){requireHost(req);await queue;return send(res,200,publicData(null,true));}
 if(method!=='POST')return send(res,404,{error:'찾을 수 없는 주소'});
 const b=await read(req);
 if(url==='/api/login'){limitLogin(req);if(!equal(b.password,PASSWORD))fail(401,'비밀번호가 올바르지 않습니다.');return send(res,200,{token:hostToken,...publicData(null,true)});}
 if(url==='/api/host/state'){requireHost(req);await transact(()=>updateHost(b.state));return send(res,200,publicData(null,true));}
 if(url==='/api/host/control'){requireHost(req);await transact(()=>{const p=project(db.host),m=p.matches.find(x=>x.key===p.active);if(b.action==='rankClose'){if(!p.id)fail(409,'대회를 먼저 등록하세요.');db.rankOpen=false;db.rankClosed=true;}else if(b.action==='voteOpen'){if(!m||m.key!==b.key||m.winner!==null||m.score.some(Boolean)||db.locked[m.key])fail(409,'경기 시작 전 미마감 투표만 열 수 있습니다.');db.active=m.key;}else if(b.action==='voteClose'){if(!m||m.key!==b.key)fail(409,'현재 경기와 일치하지 않습니다.');db.active=null;db.locked[m.key]=true;}else fail(400,'알 수 없는 명령');});return send(res,200,publicData(null,true));}
 if(url==='/api/join'){const data=await transact(()=>{if(!db.id)fail(409,'주최자가 대회를 준비하고 있습니다.');const n=typeof b.nickname==='string'?b.nickname.normalize('NFC').trim():'';if(!n||n.length>24||/[\x00-\x1f\x7f]/.test(n))fail(400,'닉네임은 1~24자로 입력하세요.');if(Object.values(db.viewers).some(v=>v.nickname.toLocaleLowerCase()===n.toLocaleLowerCase()))fail(409,'이미 사용 중인 닉네임입니다.');if(Object.keys(db.viewers).length>=500)fail(409,'관전자 최대 인원에 도달했습니다.');const t=token();db.viewers[t]={nickname:n,seq:Object.keys(db.viewers).length+1};return {token:t};});return send(res,200,{...data,...publicData(data.token)});}
 if(url==='/api/vote'){const t=viewerAuth(req);await transact(()=>{if(!db.viewers[t])fail(401,'다시 입장하세요.');const p=project(db.host),m=p.matches.find(x=>x.key===p.active);if(b.id!==db.id||!m||m.key!==b.key||db.active!==m.key||db.locked[m.key]||m.score.some(Boolean)||m.winner!==null)fail(409,'투표가 마감되었거나 경기가 변경되었습니다.');if(b.side!==0&&b.side!==1)fail(400,'선수를 선택하세요.');(db.votes[m.key]||={})[t]=b.side;});return send(res,200,publicData(t));}
 if(url==='/api/predict'){const t=viewerAuth(req);await transact(()=>{if(!db.viewers[t])fail(401,'다시 입장하세요.');const p=project(db.host),a=b.prediction,n=Math.min(4,p.names.length);if(b.id!==db.id||!db.rankOpen||db.rankClosed)fail(409,'순위 예측이 마감되었습니다.');if(!Array.isArray(a)||a.length!==n||new Set(a).size!==n||a.some(x=>!Number.isInteger(x)||x<0||x>=p.names.length))fail(400,'서로 다른 선수를 모든 순위에 지정하세요.');const v=db.viewers[t];if(!v.prediction||v.prediction.join(',')!==a.join(',')){v.prediction=a;v.predAt=Date.now();v.predSeq=db.predSeq=(db.predSeq||0)+1;}});return send(res,200,publicData(t));}
 send(res,404,{error:'찾을 수 없는 주소'});
 }catch(e){if(!e.status)console.error(e);if(!res.headersSent)send(res,e.status||503,{error:e.status?e.message:'서버 저장에 실패했습니다. 다시 시도하세요.'});}});
init().then(()=>server.listen(PORT,'0.0.0.0',()=>console.log('ARENA online port '+PORT+(persistent?' / Supabase':' / local storage')))).catch(e=>{console.error('Startup failed',e);process.exit(1);});
