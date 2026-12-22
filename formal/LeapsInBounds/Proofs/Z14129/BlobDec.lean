-- hs89 decoder section (packaging: once in CC, replacing decSeed compressed branch)
structure DS where
 code:Nat
 R:Nat
 di:Nat
 ct:Array Nat
 ds:Array Nat
def upd(ct:Array Nat)(x b:Nat):Array Nat:=
 let p:=ct[x]!;let c0:=p/2048+1-b;let c1:=p%2048+b
 ct.set! x (if c0+c1>=1024 then (c0+1)/2*2048+(c1+1)/2 else c0*2048+c1)
def f0(ct:Array Nat)(x:Nat):Nat:=
 let p:=ct[x]!;min (max (1024*(p/2048)/(p/2048+p%2048)) 1) 1023
def f0m(ct:Array Nat)(x y:Nat):Nat:=
 let p:=ct[x]!;let q:=ct[y]!
 min (max (512*(p/2048)/(p/2048+p%2048)+512*(q/2048)/(q/2048+q%2048)) 1) 1023
def bit(x:Nat)(y:Nat:=0):StateM DS Nat:=do
 let s<-get
 let bd:=s.R*(if y==0 then f0 s.ct x else f0m s.ct x y)/1024
 let b:=if s.code<bd then 0 else 1
 let mut code:=if b==0 then s.code else s.code-bd
 let mut R:=if b==0 then bd else s.R-bd
 let mut di:=s.di
 while R<778688 do
  R:=R*92;code:=code*92+(if di<s.ds.size then s.ds[di]! else 0);di:=di+1
 set {s with code:=code,R:=R,di:=di,ct:=upd (if y==0 then s.ct else upd s.ct y b) x b}
 pure b
def toks(n:Nat):Nat->Nat->Nat->Array Nat->StateM DS (Array Nat)
|0,_,_,out=>pure out
|fuel+1,prev,lf,out=>do
 if out.size>=n then pure out else
 let f<-bit (prev*2+lf)
 if f==0 then
  let mut node:=1;let mut byte:=0
  for _ in [0:8] do
   let b<-bit (512+prev*256+node) (66048+node);byte:=byte*2+b;node:=node*2+b
  toks n fuel byte f (out.push byte)
 else
  let mut b:=0;while (<-bit (66304+b))==1 do b:=b+1
  let mut m:=2^b
  for k in [0:b] do m:=m+(<-bit (66352+b*16+k))*2^(b-1-k)
  let mut c:=0;while (<-bit (66320+c))==1 do c:=c+1
  let mut d:=2^c
  for k in [0:c] do d:=d+(<-bit (66480+c*32+k))*2^(c-1-k)
  let mut o:=out
  for _ in [0:m+2] do o:=o.push o[o.size-d]!
  toks n fuel o[o.size-1]! f o
def go(out:Array Nat):List Nat->Nat->List Nat
|[],_=>[]
|l::ls,i=>(List.range l).foldl (fun a k=>a*256+out[i+k]!) 0::go out ls (i+l)
def dz(s:String)(lens:List Nat):List Nat:=
 let dg:=fun(c:Char)=>if c.toNat<34 then c.toNat-33 else if c.toNat<92 then c.toNat-34 else c.toNat-35
 let ds:=(s.toList.map dg).toArray
 let n:=lens.foldl (·+·) 0
 let out:=((toks n n 0 0 #[]).run {code:=ds[0]!*778688+ds[1]!*8464+ds[2]!*92+ds[3]!,R:=71639296,di:=4,ct:=Array.replicate 67120 2049,ds:=ds}).1
 go out lens 0
macro "¡blob" s:str lens:num* :command=>do
 let vals:=dz s.getString (lens.map (·.getNat)).toList
 let ts:Array Lean.Term:=vals.toArray.map fun v=>⟨Lean.Syntax.mkNumLit (toString v)⟩
 let bi:=Lean.mkIdent `b
 `(def $bi:ident:List Nat:=[$ts,*])
