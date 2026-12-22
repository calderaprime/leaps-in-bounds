import LeapsInBounds.Proofs.Z14129.MacroMod
import LeapsInBounds.Proofs.Z14129.AssemblyBridge open Nat List
§kc(b:Nat):Nat:=land b (¥ b 1)
§ju(b:Nat):Nat:=log2 (xor b (kc b))
@bf{b:Nat}(h:b≠0):beq b 0=zf:=by cs b with|zero=>\absurd rfl h|succ m=>rfl
pair ki §kj(d b:Nat)(a:C9.St):Bool:=!(C9.bo (be beq d a.s§a.u§0) (ju b) a.l a.m)||(a.E&&!(C9.bk a.C (ju b) a.l))
pair l3 §l9(d b:Nat)(a:C9.St):List LN:=be beq d a.s§(match a.x with|g::gs=>(ju b::g)::gs|[]=>[[ju b]])§[ju b]::a.x
pair l5 §l7(b:Nat)(a:C9.St):Nat:=¨ (¦ a.w K9) (ju b)
pair rq @r7 (e b d:Nat)(pr':LN)(a:C9.St)(h:b≠0)(f:a.j=d::pr')(c:kj d b a=ze):C9.aa (e+1) b a=C9.aa e (kc b) a:=by $hbeq:=bf h;so[kj,ju,kc]at c;so[C9.aa,hbeq,f,c,kc,kj,ju,±,²]
pair r6 @qi (e b d:Nat)(pr':LN)(a:C9.St)(h:b≠0)(f:a.j=d::pr')(c:kj d b a=zf)(hn:ble a.b a.y=ze):C9.aa (e+1) b a=(¦ 2 82,zf,a.y):=by $hbeq:=bf h;so[kj,ju,kc]at c;so[C9.aa,hbeq,f,c,hn,kc,kj,ju,±,²]
pair rj @ra (e b d:Nat)(pr':LN)(a:C9.St)(h:b≠0)(f:a.j=d::pr')(c:kj d b a=zf)(hn:ble a.b a.y=zf)(j:tb a.a (a.b-1-a.y)=ze)(hw:(beq a.B 0||blt a.b (a.y+1+a.B))=ze):C9.aa (e+1) b a=(¦ 5 82,zf,a.y):=by $hbeq:=bf h;so[kj,ju,kc]at c;so[C9.aa,hbeq,f,c,hn,j,hw,kc,kj,ju,±,²]
pair qh @sa (e b d:Nat)(pr':LN)(a:C9.St)(h:b≠0)(f:a.j=d::pr')(c:kj d b a=zf)(hn:ble a.b a.y=zf)(j:tb a.a (a.b-1-a.y)=ze)(hw:(beq a.B 0||blt a.b (a.y+1+a.B))=zf)(hbt:(!(C9.bj (C9.bm a.a a.b (a.y+1) a.B) a.A (l7 b a) (l9 d b a)))=ze):C9.aa (e+1) b a=(¦ 1 82,zf,a.y):=by $hbeq:=bf h;so[kj,ju,kc]at c;so[l9,l7,ju,kc]at hbt;cs hgs:a.x<;>so[hgs]at hbt<;>so[C9.aa,hbeq,f,c,hn,j,hw,hbt,hgs,kc,kj,ju,l9,l7,±,²]
pair ry @py(e b d:K)(C:LN)(a:S9)(h:b≠0)(f:a.j=d::C)(c:kj d b a=zf)(hn:ble a.b a.y=zf)(j:tb a.a (a.b-1-a.y)=ze)(hw:(eq a.B 0||blt a.b (a.y+1+a.B))=zf)(E:(!(J9 (M9 a.a a.b (a.y+1) a.B) a.A (l7 b a) (l9 d b a)))=zf):B9 (e+1) b a=let B:=B9 e (kc b) {a with y:=a.y+1+a.B};(¨ B.1 1048577,B.2.1,B.2.2):=by
 $D:=bf h;so[kj,ju,kc]at c;so[l9,l7,ju,kc]at E;cs A:a.x<;>so[A]at E<;>so[C9.aa,D,f,c,hn,j,hw,E,A,kc,ju,kj,l9,l7,±,²]
pair qc @q2(e b d:K)(C:LN)(a:S9)(h:b≠0)(f:a.j=d::C)(c:kj d b a=zf)(hn:ble a.b a.y=zf)(j:tb a.a (a.b-1-a.y)=zf):B9 (e+1) b a=let bq:=E9 e {a with j:=C,k:=¥ a.k d,i:=a.i+1,l:=ju b::a.l,m:=a.t::a.m,n:=G9 a.n (ju b) (¦ 1 (a.i+1)),t:=an a.t (¥ H9 (za (ju b) (ª (ju b) 1))),o:=be a.D&&eq a.C d§ju b§511,p:=go a.p (D9 (ju b)),q:=go a.q (an a.p (D9 (ju b))),r:=be eq (an (an a.p (D9 (ju b))) (¥ H9 a.q)) 0§a.r§go a.r (R9 (an a.p (D9 (ju b)))),s:=d,u:=a.z,v:=a.A,w:=l7 b a,x:=l9 d b a,y:=a.y+1};be !bq.2.1§bq§(let B:=B9 e (kc b) {a with y:=bq.2.2};(¨ (¨ bq.1 B.1) 1,B.2.1,B.2.2)):=by
 $D:=bf h;so[kj,ju,kc]at c;cs A:a.x<;>so[C9.aa,D,f,c,hn,j,A,kc,ju,kj,l9,l7,±,²]
pair ur @tg(e d:K)(C:LN)(a:S9)(f:a.j=d::C)(c:(ble 7 a.i&&(let dm:=O9 a.c a.n;blt (ln a.j) dm.1||blt a.k dm.2))=zf):E9 (e+1) a=B9 e (C9.br a.t (an (an (C9.fw d) (be eq a.o 511§H9§¥ (¦ 1 (a.o+1)) 1)) (¥ H9 a.r)))
 {a with z:=(be eq d a.s§a.u+1§1),A:=(be eq d a.s§© a.v (be eq d a.s§a.u+1§1)§a.v),B:=(be ble (be eq d a.s§© a.v (be eq d a.s§a.u+1§1)§a.v) 1§0§¨ (log2 (¥ (be eq d a.s§© a.v (be eq d a.s§a.u+1§1)§a.v) 1)) 1),C:=bn C 0,D:=!mt C,E:=(!mt C&&blt 12 (¨ d (bn C 0)))}:=by rw[f]at c;zz at c;so[C9.ar,f,c,±,²]
pair ve @tn(e:K)(a:S9)(f:a.j=[])(c:(blt (C9.cb a.n) a.c||(a.d&&blt 10 (C9.ca a.n)))=zf):E9 (e+1) a=let r:=CC.bw K5 a.h a.f a.g a.e a.n 0 0 0;(¨ 1099511627776 (© r.1 0x1000000000000000),r.2,a.y):=by
 so[C9.ar,f,c,±,²]
pair xq @xi(a:S9):E9 0 a=(¦ 3 82,zf,a.y):=by so[C9.ar]
pair m9 @nm(b:K)(a:S9):B9 0 b a=(¦ 3 82,zf,a.y):=by so[C9.aa]
