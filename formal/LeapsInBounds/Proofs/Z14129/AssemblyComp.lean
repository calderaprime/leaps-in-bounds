import LeapsInBounds.Proofs.Z14129.MacroMod
import LeapsInBounds.Proofs.Z14129.AssemblyFront8
open CC Nat List
pair uF @v2(cl:LN)(r sh:K):ln (G9 cl r sh)=(ln cl):=by uf C9.bg;split<;>!
@sj(a b:K):(a&&&b)&&&a=a&&&b:=by ay (zo).mpr;,i;so[zg];cs tb a i<;>cs tb b i<;>rfl
@nd(a b:K):a&&&(a|||b)=a:=by ay (zo).mpr;,i;so[zg,zi];cs tb a i<;>cs tb b i<;>rfl
@ml{a b c:K}(h1:a&&&b=a)(s:b&&&c=b):a&&&c=a:=by rw[<-h1,lD,s,h1]
@kt{p:K}{b:Q}{x y:K × Q × K} (hx:p<=x.2.2) (hy:p<=y.2.2):p<=(cond b x y).2.2:=by cs b<;>qz by assumption
pair oj @ps:∀f,(∀e:S9,e.y<=(E9 f e).2.2)&(∀m (e:S9),e.y<=(B9 f m e).2.2):=by
 ,f;iu f with
 |zero=>
  ex⟨λe=>³ _,λm e=>³ _⟩
 |succ f o=>
  .⟨C,l⟩:=o;co
  · ,e;cs a0:e.j with
    |nil=>
     so[C9.ar,a0];ay kt<;>\³ _
    |cons d pr'=>
     so[C9.ar,a0];rw[<-a0];ay kt
     · \³ _
     · $B:∀(c:K) (D:S9),D.y=e.y->e.y<=(B9 f c D).2.2:=λc D h=>by $:=l c D;~
       ex B _ _ ρ
  · ,m e;$a4:∀D:S9,D.y=e.y+1->e.y<=(E9 f D).2.2:=λD h=>by $:=C D;~
    $k:∀p:K,p<=(B9 f (an m (¥ m 1)) {e with y:=p}).2.2:=λp=>l (an m (¥ m 1)) {e with y:=p};cs a0:e.j with
    |nil=>
     so[C9.aa,a0];ay kt<;>\³ _
    |cons d pr'=>
     so[C9.aa,a0];rw[<-a0];ay kt
     · \³ _
     · ay kt
       · \l _ e
       · ay kt
         · \³ _
         · ay kt
           · ay kt
             · \³ _
             · ay kt
               · \³ _
               · zz;\nlt Ω (k (e.y+1+e.B))
           · ay kt
             · \a4 _ ρ
             · zz;\nlt (a4 _ ρ) (k _)
@x8(a:K):a&&&a=a:=by ay (zo).mpr;,i;so[zg];cs tb a i<;>rfl
@q5(b:Q)(x y:K):x&&&cond b x (x|||y)=x:=by cs b<;>![nd]
pair sw @t8:∀(j:LN) (e:S9),let D:=A9 j e
  D.a=e.a&D.b=e.b&D.c=e.c&D.d=e.d&D.e=e.e&D.f=e.f&D.g=e.g&D.h=e.h&D.y=e.y&D.i=e.i+(ln j)&D.j=e.j.drop (ln j)&(ln D.l)=(ln e.l)+(ln j)&(ln D.m)=(ln e.m)+(ln j)&(ln D.n)=(ln e.n)&D.k=e.k-(ma j).sum&D.t&&&e.t=D.t&e.p&&&D.p=e.p&e.q&&&D.q=e.q&e.r&&&D.r=e.r:=by
 ,j;iu j with
 |nil=>
  ,e;![C9.ac]
 |cons r j o=>
  ,e;let d:=ae r;let E:=bp e.j [];let bu:=be eq d e.s§e.u+1§1;let bh:=be eq d e.s§© e.v bu§e.v;let q:=D9 r;let new2:=an e.p q;let up22:=be eq (an new2 (¥ H9 e.q)) 0 §e.r§go e.r (R9 new2)
  let gsRev2:=be eq d e.s§(match e.x with|g::gs=>(r::g)::gs|[]=>[[r]]) §[r]::e.x
  let A:S9:=({e with j:=E,k:=¥ e.k d,i:=e.i+1,l:=r::e.l,m:=e.t::e.m,n:=G9 e.n r (¦ 1 (e.i+1)),t:=an e.t (¥ H9 (za r (ª r 1))),o:=(be !mt E&&eq (bn E 0) d§r§511),p:=go e.p q,q:=go e.q new2,r:=up22,s:=d,u:=bu,v:=bh,w:=¨ (¦ e.w K9) r,x:=gsRev2}:S9);$heq:A9 (r::j) e=A9 j A:=ρ;.⟨d3,hnb,d4,hbal,d5,d6,d7,d8,hpos,hi,a0,i1,i2,aZ,mP,ht,hs1,hs2,hup2⟩:=o A;rw[heq];$dZ:e.j.drop ((ln j)+1)=E.drop (ln j):=by
   cs h:e.j with
   |nil=>![E,h] |cons a p=>![E,h]
  $i3:A.i=e.i+1:=ρ;$i4:(ln A.l)=(ln e.l)+1:=ρ;$i5:(ln A.m)=(ln e.m)+1:=ρ;$i6:A.k=e.k-ae r:=ρ;rf⟨d3,hnb,d4,hbal,d5,d6,d7,d8,hpos,by so[zv];og,?_,by so[zv];og,by so[zv];og,by rw[aZ];\v2 e.n r _,by so[nC,zu];og,ml ht (sj e.t _),ml (nd e.p q) hs1,ml (nd e.q new2) hs2,ml (q5 _ e.r _) hup2⟩;rw[a0];\dZ.symm
@ke{M:K}{b:Q}{x y:K × Q × K} (hx:x.2.2<=M) (hy:y.2.2<=M):(cond b x y).2.2<=M:=by cs b<;>qz by assumption
pair o8 @oz:∀f,(∀e:S9,(E9 f e).2.2<=max e.y e.b)&(∀m (e:S9),(B9 f m e).2.2<=max e.y e.b):=by
 ,f;iu f with
 |zero=>
  ex⟨λe=>¶ _ _,λm e=>¶ _ _⟩
 |succ f o=>
  .⟨C,l⟩:=o;co
  · ,e;cs a0:e.j with
    |nil=>
     so[C9.ar,a0];ay ke<;>\¶ _ _
    |cons d pr'=>
     so[C9.ar,a0];rw[<-a0];ay ke
     · \¶ _ _
     · $B:∀(c:K) (D:S9),D.y=e.y->D.b=e.b->(B9 f c D).2.2<=max e.y e.b:=λc D u hn=>by $:=l c D;~
       ex B _ _ ρ ρ
  · ,m e;$a4:∀D:S9,D.y=e.y+1->D.b=e.b->e.y<e.b->(E9 f D).2.2<=max e.y e.b:=λD u hn n=>by $:=C D;~
    $k:∀p:K,p<=max e.y e.b->(B9 f (an m (¥ m 1)) {e with y:=p}).2.2<=max e.y e.b:=λp u=>by
      $h:=l (an m (¥ m 1)) {e with y:=p};zz at h;~
    cs a0:e.j with
    |nil=>
     so[C9.aa,a0];ay ke<;>\¶ _ _
    |cons d pr'=>
     cs hC:ble e.b e.y with
     |true=>
      so[C9.aa,a0,hC];rw[<-a0];ay ke
      · \¶ _ _
      · ay ke
        · \l _ e
        · \¶ _ _
     |false=>
      $n:e.y<e.b:=by
       $:¬e.b<=e.y:=by rw[<-ble_eq];![hC]
       og
      cs hE:(eq e.B 0||blt e.b (e.y+1+e.B)) with
      |true=>
       so[C9.aa,a0,hC,hE,±,²];rw[<-a0];ay ke
       · \¶ _ _
       · ay ke
         · \l _ e
         · ay ke
           · \¶ _ _
           · ay ke
             · \a4 _ ρ ρ n
             · zz;\k _ (a4 _ ρ ρ n)
      |false=>
       $hle:e.y+1+e.B<=e.b:=by
        so[Bool.or_eq_false_iff]at hE;$s:=hE.2;uf blt at s;$:¬e.b+1<=e.y+1+e.B:=by rw[<-ble_eq];![s]
        og
       so[C9.aa,a0,hC];rw[<-a0];ay ke
       · \¶ _ _
       · ay ke
         · \l _ e
         · ay ke
           · \¶ _ _
           · ay ke
             · ay ke
               · \¶ _ _
               · ay ke
                 · \¶ _ _
                 · zz;\k _ Ω
             · ay ke
               · \a4 _ ρ ρ n
               · zz;\k _ (a4 _ ρ ρ n)
pair xn @xd{f:K}{e:S9}(h:e.y<=e.b):(E9 f e).2.2<=e.b:=by $:=(oz f).1 e;~
pair yi @xl{f m:K}{e:S9}(h:e.y<=e.b):(B9 f m e).2.2<=e.b:=by $:=(oz f).2 m e;~
pair te @um(f:K)(j:LN)(e:S9)(ad:K):ad<=(E9 f {A9 j e with y:=ad}).2.2&(E9 f {A9 j e with y:=ad}).2.2<=max ad e.b:=by $e0:=t8 j e;$h1:=(ps f).1 {A9 j e with y:=ad};$s:=(oz f).1 {A9 j e with y:=ad};$hnb:=e0.2.1;$u:({A9 j e with y:=ad}).y=ad:=ρ;$hn:({A9 j e with y:=ad}).b=(A9 j e).b:=ρ;co<;>~
