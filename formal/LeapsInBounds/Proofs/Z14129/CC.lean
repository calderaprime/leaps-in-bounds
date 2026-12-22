notation "LN"=>List Nat notation "K"=>Nat notation "L"=>List notation "Q"=>Bool notation "ρ"=>rfl notation "eq"=>Nat.beq notation "an"=>Nat.land notation "go"=>Nat.lor notation "za"=>Nat.xor notation "gt"=>List.getD notation "rs"=>List.reverse notation "bp"=>List.tailD notation "bn"=>List.headD notation "mt"=>List.isEmpty notation "tb"=>Nat.testBit notation "ln"=>List.length
notation "¤"=>K×K×LN×K infixr:35 " & "=>And open Lean.Parser.Command in macro "§" n:declId sig:optDeclSig ":=" v:term:command=>`(def $n $sig := $v)
notation "¥"=>Nat.sub notation "¨"=>Nat.add notation "©"=>Nat.mul notation "¦"=>Nat.shiftLeft notation "ª"=>Nat.shiftRight notation "ndv"=>Nat.div notation "¸"=>Nat.max notation "®"=>Nat.min notation "¯"=>Nat.pow notation "°"=>Nat.mod notation "ze"=>true notation "zf"=>false
syntax:65 "be" term:30 "§" term:55 "§" term:55:term macro_rules|`(be $c § $a § $b)=>`(cond $c $a $b)
def pd:K->LN
 |0=>[]
 |n+1=>pd ((n+1)/10)++[(n+1)%10]
def pp:K->LN
 |0=>[]
 |n+1=>pp ((n+1)/1000)++[(n+1)%1000]
def decSeed(s:String):Nat:=
 let dg:=fun (c:Char)=>if c.toNat<34 then c.toNat-33 else if c.toNat<92 then c.toNat-34 else c.toNat-35
 if s.startsWith " " then
  let ds:=(s.toList.drop 1).map dg
  let n:=ds[0]!*8464+ds[1]!*92+ds[2]!
  let digits:=(ds.drop 7).toArray
  Id.run do
   let mut x:=ds[3]!*778688+ds[4]!*8464+ds[5]!*92+ds[6]!
   let mut di:=0;let mut prev:=0;let mut acc:=0
   let mut counts:=Array.replicate 65536 2049
   for _ in [0:n] do
    let mut node:=1;let mut byte:=0
    for _ in [0:8] do
     let key:=prev*256+node;let p:=counts[key]!
     let c0:=p/2048;let c1:=p%2048
     let f0:=min (max (1024*c0/(c0+c1)) 1) 1023
     let slot:=x%1024;let bit:=if slot<f0 then 0 else 1
     x:=(if bit==0 then f0 else 1024-f0)*(x/1024)+(slot-(if bit==0 then 0 else f0))
     while x<778240 do
      x:=x*92+(if di<digits.size then digits[di]! else 0);di:=di+1
     let c0':=if bit==0 then c0+1 else c0
     let c1':=if bit==1 then c1+1 else c1
     let r:=c0'+c1'>=1024
     counts:=counts.set! key ((if r then (c0'+1)/2 else c0')*2048+(if r then (c1'+1)/2 else c1'))
     byte:=byte*2+bit;node:=node*2+bit
    acc:=acc*256+byte;prev:=byte
   pure acc
 else s.foldl (fun acc c=>acc*92+dg c) 0
macro "!" n:ident s:term:max a:num b:num c:num:command=>do
 let av:=fun (t:Lean.Syntax)=>match t with|.atom _ v=>v|_=>""
 let v:=if s.raw.getKind==`str then av s.raw[0] else ""
 let st:Lean.Term←if v.startsWith "\"" then
   pure ⟨Lean.Syntax.mkNumLit (toString (decSeed ((v.drop 1).dropEnd 1).copy))⟩
  else pure s
 `(set_option maxRecDepth 10000000 in def $n := ($st,$a,pd $b,$c))
macro "†" n:ident s:term:max:command=>do
 let av:=fun (t:Lean.Syntax)=>match t with|.atom _ v=>v|_=>""
 let v:=av s.raw[0]
 let st:Lean.Term:=⟨Lean.Syntax.mkNumLit (toString (decSeed ((v.drop 1).dropEnd 1).copy))⟩
 `(def $n := $st)
def fx:K->K|4=>4|7=>7|20=>3145738|27=>3145740|257=>30408798|567=>61866081|653=>0x11000010004000067|709=>0x5900002000430006c|731=>0x1e000030004400070|732=>0x11000010004400071|1167=>0x4620003700060000d2|1390=>106954911|1487=>0x431000350009900121|1588=>0xa90002e0007900119|1679=>0x10000070008b000f4|1723=>147849464|1817=>0x8800024000ae0015a|1916=>0xc00003000880014d|1924=>188744043|2232=>0xd800002000c40017f|3412=>0x73600084000c900217|6325=>549454937|6737=>0x9c0000c0022000479|7257=>0x5b0002500237004b5|8022=>0x220000300257004f2|9057=>544212480|11558=>951060149|13552=>0x3400002003b100f93|20034=>0x4510006e0044700e39|42059=>2662339060|42481=>2677019140|_=>0
macro "#" i:term:max* :command=>do
 let j:=Lean.mkIdent `j
 let o:=Lean.mkIdent `o
 let alln:=Lean.mkIdent `all
 let pn:=fun (s:String)=>if s.startsWith "0x" then (s.drop 2).foldl (fun a c=>a*16+(if c<='9' then c.toNat-48 else c.toNat-87)) 0 else s.toNat!
 let av:=fun (t:Lean.Syntax)=>match t with|.atom _ v=>v|_=>""
 let mut ts:Array Lean.Term:=#[]
 let mut last:=0
 let mut py:=0
 let mut ppv:=0
 for it in i do
  let stx:=it.raw
  if stx.getKind==`num then
   let n:=pn (av stx[0]);last:=n
   let sn:=Lean.mkIdent (Lean.Name.mkSimple s!"s{n}")
   ts:=ts.push (←`($j $sn (fx $sn.2.1) $sn.2.1))
  else if stx.getKind==`«term[_]» then
   let es:=stx[1].getArgs.filter (fun e=>e.getKind==`num)
   for n in [pn (av es[0]![0]):pn (av es[1]![0])+1] do
    last:=n
    let sn:=Lean.mkIdent (Lean.Name.mkSimple s!"s{n}")
    ts:=ts.push (←`($j $sn (fx $sn.2.1) $sn.2.1))
  else
   let es:=(#[stx[1][0]]++stx[1][2].getArgs.filter (fun e=>!e.isAtom)).map (fun e=>(⟨e⟩:Lean.Term))
   if es.size==2 then
    let n:=pn (av es[0]!.raw[0]);last:=n
    let sn:=Lean.mkIdent (Lean.Name.mkSimple s!"s{n}")
    ts:=ts.push (←`($j $sn $(es[1]!) $sn.2.1))
   else
    let (n,pi,ai):=if es.size==5 then (pn (av es[0]!.raw[0]),1,2) else (last,0,1)
    last:=n
    let sn:=Lean.mkIdent (Lean.Name.mkSimple s!"s{n}")
    let mut pv:=pn (av es[pi]!.raw[0])
    if pv<10000 then pv:=ppv+pv
    ppv:=pv
    let pt:Lean.Term:=⟨Lean.Syntax.mkNumLit (toString pv)⟩
    let adt:Lean.Term:=if es.size==3 then ⟨Lean.Syntax.mkNumLit (toString (py+1))⟩ else es[ai]!
    let (xt,yt):=if es.size==3 then (es[1]!,es[2]!) else (es[ai+1]!,es[ai+2]!)
    py:=pn (av yt.raw[0])
    ts:=ts.push (←`($o $sn (pp $pt) $adt $xt $yt))
 let mut t:Option Lean.Term:=none
 for u in ts.reverse do t:=some (←match t with|none=>`($u)|some v=>`($u & $v))
 match t with|some u=>`(set_option maxRecDepth 10000000 in set_option synthInstance.maxSize 1024 in theorem $alln:ident : $u := by decide+kernel)|none=>`(theorem $alln:ident:True:=trivial)
notation "¢"=>0x454208 notation "£"=>0x9a48
macro "ojx":command=>do
 let ky:=Lean.mkIdent `ky
 let o:=Lean.mkIdent `o
 let j:=Lean.mkIdent `j
 `(abbrev $o:ident (e:¤)(p:LN)(ad x y:K):Prop:=$ky e p ad=(x,ze,y)
   abbrev $j:ident (e:¤)(x y:K):Prop:=$o e [] 0 x y)
namespace CC
open Nat
set_option maxHeartbeats 0
set_option maxRecDepth 10000000
§al:=(1<<<16384)-1 §z0:=al/((1<<<1)+1) §z1:=al/((1<<<2)+1) §z2:=al/((1<<<4)+1) §z3:=al/((1<<<8)+1) §z4:=al/((1<<<16)+1) §z5:=al/((1<<<32)+1) §z6:=al/((1<<<64)+1) §z7:=al/((1<<<128)+1) §z8:=al/((1<<<256)+1) §z9:=al/((1<<<512)+1) §ll:=al/((1<<<1024)+1) §lf:=al/((1<<<2048)+1) §la:=al/((1<<<4096)+1) §kx:=al/((1<<<8192)+1) §a0:=za al z0 §a1:=za al z1 §a2:=za al z2 §a3:=za al z3 §a4:=za al z4 §a5:=za al z5 §a6:=za al z6 §a7:=za al z7 §a8:=za al z8 §a9:=za al z9 §ma:=za al ll §l6:=za al lf §lz:=za al la §ls:=za al kx §fr:=al §gd:=an fr z0 §gf:=an fr a0 §gg:=an gd z1 §gh:=go (an gf z1) (an gd a1) §gi:=an gf a1 §gj:=an gg z2 §gk:=go (an gh z2) (an gg a2) §gl:=go (an gi z2) (an gh a2) §gm:=an gi a2 §gn:=an gj z3 §gq:=go (an gk z3) (an gj a3) §gr:=go (an gl z3) (an gk a3) §gu:=go (an gm z3) (an gl a3) §gv:=an gm a3 §gw:=an gn z4 §gx:=go (an gq z4) (an gn a4) §gy:=go (an gr z4) (an gq a4) §gz:=go (an gu z4) (an gr a4) §he:=go (an gv z4) (an gu a4) §hg:=an gv a4 §hh:=an gw z5 §hl:=go (an gx z5) (an gw a5) §ho:=go (an gy z5) (an gx a5) §ia:=go (an gz z5) (an gy a5) §ib:=go (an he z5) (an gz a5) §ic:=go (an hg z5) (an he a5) §ie:=an hg a5 §ig:=an hh z6 §ii:=go (an hl z6) (an hh a6) §ij:=go (an ho z6) (an hl a6) §ik:=go (an ia z6) (an ho a6) §il:=go (an ib z6) (an ia a6) §im:=go (an ic z6) (an ib a6) §io:=go (an ie z6) (an ic a6) §ip:=an ie a6 §iq:=an ig z7 §ir:=go (an ii z7) (an ig a7) §it:=go (an ij z7) (an ii a7) §iu:=go (an ik z7) (an ij a7) §iv:=go (an il z7) (an ik a7) §iw:=go (an im z7) (an il a7) §ix:=go (an io z7) (an im a7) §iy:=go (an ip z7) (an io a7) §iz:=an ip a7 §ja:=an iq z8 §jb:=go (an ir z8) (an iq a8) §jc:=go (an it z8) (an ir a8) §jd:=go (an iu z8) (an it a8) §je:=go (an iv z8) (an iu a8) §jf:=go (an iw z8) (an iv a8) §jg:=go (an ix z8) (an iw a8) §jh:=go (an iy z8) (an ix a8) §ji:=go (an iz z8) (an iy a8) §jj:=an iz a8 §dq:=an ja z9 §dr:=go (an jb z9) (an ja a9) §dt:=go (an jc z9) (an jb a9) §du:=go (an jd z9) (an jc a9) §dv:=go (an je z9) (an jd a9) §dw:=go (an jf z9) (an je a9) §dx:=go (an jg z9) (an jf a9) §dy:=go (an jh z9) (an jg a9) §dz:=go (an ji z9) (an jh a9) §ea:=go (an jj z9) (an ji a9) §dc:=an jj a9 §eb:=an dq ll §ec:=go (an dr ll) (an dq ma) §ed:=go (an dt ll) (an dr ma) §ee:=go (an du ll) (an dt ma) §ef:=go (an dv ll) (an du ma) §eg:=go (an dw ll) (an dv ma) §eh:=go (an dx ll) (an dw ma) §ei:=go (an dy ll) (an dx ma) §ej:=go (an dz ll) (an dy ma) §ek:=go (an ea ll) (an dz ma) §dd:=go (an dc ll) (an ea ma) §de:=an dc ma §el:=an eb lf §em:=go (an ec lf) (an eb l6) §en:=go (an ed lf) (an ec l6) §eo:=go (an ee lf) (an ed l6) §ep:=go (an ef lf) (an ee l6) §er:=go (an eg lf) (an ef l6) §es:=go (an eh lf) (an eg l6) §et:=go (an ei lf) (an eh l6) §eu:=go (an ej lf) (an ei l6) §ev:=go (an ek lf) (an ej l6) §df:=go (an dd lf) (an ek l6) §dg:=go (an de lf) (an dd l6) §dh:=an de l6 §ew:=an el la §ex:=go (an em la) (an el lz) §ey:=go (an en la) (an em lz) §ez:=go (an eo la) (an en lz) §fa:=go (an ep la) (an eo lz) §fb:=go (an er la) (an ep lz) §fc:=go (an es la) (an er lz) §fd:=go (an et la) (an es lz) §fe:=go (an eu la) (an et lz) §ff:=go (an ev la) (an eu lz) §di:=go (an df la) (an ev lz) §dj:=go (an dg la) (an df lz) §dk:=go (an dh la) (an dg lz) §dl:=an dh lz §fs:=an ew kx §ft:=go (an ex kx) (an ew ls) §fu:=go (an ey kx) (an ex ls) §fv:=go (an ez kx) (an ey ls) §fx:=go (an fa kx) (an ez ls) §fy:=go (an fb kx) (an fa ls) §fz:=go (an fc kx) (an fb ls) §ga:=go (an fd kx) (an fc ls) §gb:=go (an fe kx) (an fd ls) §gc:=go (an ff kx) (an fe ls) §fh:=go (an di kx) (an ff ls) §fi:=go (an dj kx) (an di ls) §fj:=go (an dk kx) (an dj ls) §fk:=go (an dl kx) (an dk ls) §fm:=an dl ls §w0:=fs §w1:=ft §w2:=fu §w3:=fv §w4:=fx §w5:=fy §w6:=fz §w7:=ga §w8:=gb §w9:=gc §nk:=fh §na:=fi §nq:=fj §nl:=fk §n8:=fm §jm:=(1<<<512)-1 §dn:=(1<<<1024)-1 §dp:=(1<<<2048)-1 §fp:=(1<<<4096)-1 §fq:=(1<<<8192)-1
§ae(x:K) :K:=
 let x:=¥ x (an (ª x 1) 0x5555);let x:=¨ (an x 0x3333) (an (ª x 2) 0x3333);let x:=an (¨ x (ª x 4)) 0x0f0f
 an (¨ x (ª x 8)) 0xff
§da(n:K) :K:=match n with
 |0=>1 |1=>1 |2=>2 |3=>6 |4=>24 |5=>120 |6=>720
 |7=>5040 |8=>40320 |9=>362880 |10=>3628800
 |11=>39916800 |12=>479001600 |13=>6227020800 |_=>1
def jk:K->LN->K × LN
 |0,x::xs=>(x,xs)
 |n+1,x::xs=>let p:=jk n xs;(p.1,x::p.2)
 |_,[]=>(0,[])
def cw:K->K->LN->K->K
 |0,_,_,B=>B
 |n+1,r,xs,B=>
  let f:=da n;let p:=jk (ndv r f) xs
  cw n (° r f) p.2 (¨ (¦ B 9) p.1)
§fn(n:K) :K:=match n with
 |0=>1 |1=>512 |2=>262144 |3=>134217728 |4=>68719476736
 |5=>35184372088832 |6=>0x40000000000000 |7=>0x8000000000000000
 |8=>0x1000000000000000000 |9=>0x200000000000000000000
 |10=>0x40000000000000000000000 |11=>0x8000000000000000000000000
 |12=>0x1000000000000000000000000000
 |13=>0x200000000000000000000000000000 |_=>1
def bs:L (LN)->K->K->K->K
 |[],_,suffix,_=>suffix
 |gRev::gs,rank,suffix,mult=>
  let f:=da (ln gRev);let gp:=cw (ln gRev) (° rank f) (rs gRev) 0
  bs gs (ndv rank f)
   (¨ (© gp mult) suffix) (© mult (fn (ln gRev)))
def km(x:K) :LN->LN
 |[]=>[x]
 |y::ys=>be ble y x§x::y::ys§y::km x ys
def cc:LN->K->K
 |[],B=>B
 |t::ts,B=>cc ts (¨ (¦ B 1) t)
§cy(q0:K) :K:=
 let q:=q0;let q:=go q (¦ (an q z0) 1);let q:=go q (¦ (an q z1) 2);let q:=go q (¦ (an q z2) 4);let q:=go q (¦ (an q z3) 8);let q:=go q (¦ (an q z4) 16);let q:=go q (¦ (an q z5) 32);let q:=go q (¦ (an q z6) 64);let q:=go q (¦ (an q z7) 128);let q:=go q (¦ (an q z8) 256);let q:=go q (¦ (an q z9) 512);let q:=go q (¦ (an q ll) 1024);let q:=go q (¦ (an q lf) 2048);let q:=go q (¦ (an q la) 4096);let q:=go q (¦ (an q kx) 8192)
 q
§cf(b:K) :K:=
 let q:=w4;let q:=be eq (an b z0) 0§q§an q z0;let q:=be eq (an b z1) 0§q§an q z1;let q:=be eq (an b z2) 0§q§an q z2;let q:=be eq (an b z3) 0§q§an q z3;let q:=be eq (an b z4) 0§q§an q z4;let q:=be eq (an b z5) 0§q§an q z5;let q:=be eq (an b z6) 0§q§an q z6;let q:=be eq (an b z7) 0§q§an q z7;let q:=be eq (an b z8) 0§q§an q z8;let q:=be eq (an b z9) 0§q§an q z9;let q:=be eq (an b ll) 0§q§an q ll;let q:=be eq (an b lf) 0§q§an q lf;let q:=be eq (an b la) 0§q§an q la;let q:=be eq (an b kx) 0§q§an q kx
 q
§jz(b:K) :K:=be !(eq (an b w8) 0)§8§be !(eq (an b w9) 0)§9§be !(eq (an b nk) 0)§10§be !(eq (an b na) 0)§11§be !(eq (an b nq) 0)§12§be !(eq (an b nl) 0)§13§be !(eq (an b w7) 0)§7§be !(eq (an b w6) 0)§6§be !(eq (an b w5) 0)§5§be !(eq (an b w4) 0)§4§be !(eq (an b w3) 0)§3§be !(eq (an b w2) 0)§2§be !(eq (an b w1) 0)§1§be !(eq (an b w0) 0)§0§14
§ch(lo hi au A:K) :K:=(be ble lo 0 && ble 0 hi§(be eq au 0§an w0 (za al (¥ A 1))§w0)§0)||| (be ble lo 1 && ble 1 hi§(be eq au 1§an w1 (za al (¥ A 1))§w1)§0)||| (be ble lo 2 && ble 2 hi§(be eq au 2§an w2 (za al (¥ A 1))§w2)§0)||| (be ble lo 3 && ble 3 hi§(be eq au 3§an w3 (za al (¥ A 1))§w3)§0)||| (be ble lo 4 && ble 4 hi§(be eq au 4§an w4 (za al (¥ A 1))§w4)§0)||| (be ble lo 5 && ble 5 hi§(be eq au 5§an w5 (za al (¥ A 1))§w5)§0)||| (be ble lo 6 && ble 6 hi§(be eq au 6§an w6 (za al (¥ A 1))§w6)§0)||| (be ble lo 7 && ble 7 hi§(be eq au 7§an w7 (za al (¥ A 1))§w7)§0)||| (be ble lo 8 && ble 8 hi§(be eq au 8§an w8 (za al (¥ A 1))§w8)§0)||| (be ble lo 9 && ble 9 hi§(be eq au 9§an w9 (za al (¥ A 1))§w9)§0)||| (be ble lo 10 && ble 10 hi§(be eq au 10§an nk (za al (¥ A 1))§nk)§0)||| (be ble lo 11 && ble 11 hi§(be eq au 11§an na (za al (¥ A 1))§na)§0)||| (be ble lo 12 && ble 12 hi§(be eq au 12§an nq (za al (¥ A 1))§nq)§0)||| (be ble lo 13 && ble 13 hi§(be eq au 13§an nl (za al (¥ A 1))§nl)§0)||| (be ble lo 14 && ble 14 hi§(be eq au 14§an n8 (za al (¥ A 1))§n8)§0)
def cg(p:K->K × Q) :K->K->K × Q
 |0,b=>(0,eq b 0)
 |n+1,b=>be eq b 0§(0,ze)§
  let rest:=an b (¥ b 1);let r1:=p (za b rest)
  be !r1.2§r1§
  let r2:=cg p n rest
  (¨ r1.1 r2.1,r2.2)
def cz(cd av:K) :K->K->K->K->K->K->K->K × Q
 |0,bx,_,_,_,_,_=>(0,!(eq bx 0))
 |n+1,bx,au,A,s1,s2,s3=>
  let pool:=ch (ndv (¨ bx n) (¨ n 1))
     (® au (¥ bx (© cd n))) au A
  let opts:=an (an pool av) (za al (cy s3))
  be eq n 0§(1,eq opts 0)§
  let r:=cg (λb=>
   let q:=cf b
   cz cd av n (¥ bx (jz b)) (jz b) b
    (go s1 q) (go s2 (an s1 q)) (go s3 (an s2 q)))
   6476 opts
  (¨ r.1 1,r.2)
def bw(left bx bt cd av:K) :
  LN->K->K->K->K × Q
 |[],s1,s2,s3=>cz cd av left bx bt 1 s1 s2 s3
 |y::ys,s1,s2,s3=>
  let q:=cf (¦ 1 y)
  bw left bx bt cd av ys
   (go s1 q) (go s2 (an s1 q)) (go s3 (an s2 q))
end CC