import LeapsInBounds.Proofs.Z14129.MacroMod
import LeapsInBounds.Proofs.Z14129.AssemblyStep
open Nat List CC
pairReg ps oj
pair kv §ld(d:K)(e:LN)(c:S9)(r:K):S9:={c with j:=e,k:=¥ c.k d,i:=c.i+1,l:=r::c.l,m:=c.t::c.m,n:=G9 c.n r (¦ 1 (c.i+1)),t:=an c.t (¥ H9 (za r (ª r 1))),o:=be c.D&&eq c.C d§r§511,p:=go c.p (D9 r),q:=go c.q (an c.p (D9 r)),r:=be eq (an (an c.p (D9 r)) (¥ H9 c.q)) 0§c.r§go c.r (R9 (an c.p (D9 r))),s:=d,u:=c.z,v:=c.A,w:=¨ (¦ c.w K9) r,x:=be eq d c.s§(match c.x with|g::gs=>(r::g)::gs|[]=>[[r]])§[r]::c.x,y:=c.y+1}
pair pu §ru(l f d:K)(e:LN)(c:S9):Prop:=kj d f c=ze&(B9 l (kc f) c).2.1=ze\/kj d f c=zf&ble c.b c.y=zf&(tb c.a (c.b-1-c.y)=ze&(eq c.B 0||blt c.b (c.y+1+c.B))=zf&(!(J9 (M9 c.a c.b (c.y+1) c.B) c.A (l7 f c) (l9 d f c)))=zf&(B9 l (kc f) {c with y:=c.y+1+c.B}).2.1=ze\/tb c.a (c.b-1-c.y)=zf&∃E,c.y+1<=E&(E9 l (ld d e c (ju f))).2.1=ze&(E9 l (ld d e c (ju f))).2.2=E&(B9 l (kc f) {c with y:=E}).2.1=ze)
pair jn @jo(l f d:K)(e:LN)(c:S9) (v:f≠0) (u:c.j=d::e) (s:(B9 (l+1) f c).2.1=ze):ru l f d e c:=by
 bq C:kj d f c=ze
 · left;rf⟨C,?_⟩;rw[r7 l f d e c v u C]at s;\s
 · right;$o:=kg C;bq hn:ble c.b c.y=ze
   · rw[qi l f d e c v u o hn]at s;!at s
   · $G:=kg hn;rf⟨o,G,?_⟩;bq w:tb c.a (c.b-1-c.y)=ze
     · left;bq hw:(eq c.B 0|| blt c.b (c.y+1+c.B))=ze
       · rw[ra l f d e c v u o G w hw]at s;!at s
       · $hw2:=kg hw;bq hbt:(!(J9 (M9 c.a c.b (c.y+1) c.B) c.A (l7 f c) (l9 d f c)))=ze
         · rw[sa l f d e c v u o G w hw2 hbt]at s;!at s
         · $hbt2:=kg hbt;rf⟨w,hw2,hbt2,?_⟩;rw[py l f d e c v u o G w hw2 hbt2]at s;qz s
     · right;$hsb2:=kg w;rf⟨hsb2,?_⟩;rw[q2 l f d e c v u o G hsb2]at s;$m:(be !(E9 l (ld d e c (ju f))).2.1
        §E9 l (ld d e c (ju f)) §let res:=B9 l (kc f) {c with y:=(E9 l (ld d e c (ju f))).2.2};(¨ (¨ (E9 l (ld d e c (ju f))).1 res.1) 1,res.2.1,res.2.2)).2.1=ze:=s
       bq hch:(E9 l (ld d e c (ju f))).2.1=ze
       · rw[hch]at m;so[Bool.not_true,²]at m;rf⟨(E9 l (ld d e c (ju f))).2.2,?_,hch,ρ,m⟩
         rf nlt ?_ ((ps l).1 _);\³ _
       · $hch2:=kg hch;rw[hch2]at m;so[Bool.not_false,±]at m;rw[hch2]at m;\ab m Δ
pair nc §nj(c:S9):Prop:=c.r<2^ˉ&c.p<2^ˉ&c.q<2^ˉ&c.t<=255&c.o<=511&(ln c.n)=9&(ln c.l)=c.i&(ln c.m)=c.i&c.k=c.j.sum&(∀x∈c.l,x<ˉ)&∀x∈c.m,x<=255
@u8(ap:LN)(r sh:K)(h:(ln ap)=9):ln (G9 ap r sh)=9:=by match ap,h with|[c0,c1,c2,c3,c4,c5,c6,c7,c8],_=>rfl
@ul(ap:LN)(r sh:K)(h:(ln ap)=8):ln (G8 ap r sh)=8:=by match ap,h with|[c0,c1,c2,c3,c4,c5,c6,c7],_=>rfl
@jp{a b k:K}(h:a<=b):¦ a k<=¦ b k:=by
 $A:a<<<k<=b<<<k:=by rw[Nat.shiftLeft_eq,Nat.shiftLeft_eq];\Nat.mul_le_mul_right (2^k) h
 ex A
@vt{x p k n:K}(h:¦ p k<2^n):¦ (an x p) k<2^n:=÷ (jp nar) h
pair mj @me{b j q:K}(h:q<2^ˉ):Front9.kl b j q<2^ˉ:=by
 uf Front9.kl;cs tb b j<;>so[±,²]
 · \÷ nal h
 · \h
@ph(r:K):D9 r<2^ˉ:=by
 rw[Front9.nf];\me (me (me (me (me (me (me (me (me (by zb)))))))))
@om(r:K):D8 r<2^˙:=by
 rw[Front8.nf];\mj (mj (mj (mj (mj (mj (mj (mj (by zb))))))))
@ti{q p k n:K}(h:q<2^n) (u:¦ p k<2^n):go q (¦ (an q p) k)<2^n:=¾ h (vt u)
@fo{n:K}(kk:K->K):∀js q,q<2^n->(∀j,j∈js->¦ (kk j) (2^j)<2^n)->Front9.ms kk js q<2^n
 |[],q,h,_=>h |j::js,q,h,u=>fo kk js _ (ti h (u j (by !))) (λi hi=>u i (by ![hi]))
@u0{q:K}(h:q<2^ˉ):R9 q<2^ˉ:=by rw[Front9.m5];ay fo _ _ _ h;,j hj;!at hj;rc hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>zb
@tu{q:K}(h:q<2^˙):R8 q<2^˙:=by rw[Front8.m5];ay fo _ _ _ h;,j hj;!at hj;rc hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>zb
pair tm @uz(d:K)(e:LN)(c:S9)(r:K) (hu:c.r<2^ˉ) (A:c.p<2^ˉ) (D:c.q<2^ˉ):(ld d e c r).r<2^ˉ&(ld d e c r).p<2^ˉ&(ld d e c r).q<2^ˉ&(ld d e c r).t<=c.t&(ld d e c r).j=e&(ld d e c r).l=r::c.l&(ld d e c r).i=c.i+1&(ld d e c r).y=c.y+1:=by
 rf⟨?_,?_,?_,nal,ρ,ρ,ρ,ρ⟩
 · uf ld;zz;cs eq (an (an c.p (D9 r)) (¥ H9 c.q)) 0<;>so[±,²]
   · \¾ hu (u0 (÷ nar (ph r)))
   · \hu
 · \¾ A (ph r)
 · \¾ D (÷ nar (ph r))
pair yn @xt(d:K)(e:LN)(c:S9)(r:K)(u:c.j=d::e)(B:r<ˉ)(h:nj c):nj (ld d e c r):=by
 .⟨hu,A,D,z,ζ,mN,hv,lX,mP,mO,htr⟩:=h;$v:=uz d e c r hu A D;rf⟨v.1,v.2.1,v.2.2.1,nlt v.2.2.2.1 z,?_,u8 c.n r _ mN,?_,?_,?_,?_,?_⟩
 · :(be c.D&&eq c.C d§r§511)<=511;cs c.D&&eq c.C d<;>so[±,²]<;>~
 · :ln (r::c.l)=c.i+1;![hv]
 · :ln (c.t::c.m)=c.i+1;![lX]
 · :c.k-d=e.sum;rw[mP,u];![zu]
 · ,x y;rc (zs).mp y with rfl|y
   · \B
   · \mO x y
 · ,x y;rc (zs).mp y with rfl|y
   · \z
   · \htr x y
