import LeapsInBounds.Proofs.Z14129.CC
open CC Nat
notation "kV"=>Nat.lt_of_lt_of_le notation "kW"=>Nat.max_le notation "kX"=>Nat.add_comm notation "kY"=>Nat.mul_assoc notation "kZ"=>Nat.two_pow_pos notation "lA"=>Nat.div_div_eq_div_mul notation "lB"=>Nat.le_of_not_lt notation "lC"=>Nat.le_max_right notation "lD"=>Nat.and_assoc notation "lE"=>Nat.le_trans notation "lF"=>Nat.zero_add notation "lG"=>Nat.pow_add notation "lH"=>Nat.one_lt_two_pow notation "lI"=>List.range
notation "mR"=>Nat.testBit_eq_decide_div_mod_eq notation "mS"=>List.append_assoc notation "mU"=>if_neg notation "mV"=>if_pos notation "mW"=>List.map_append notation "mX"=>List.mem_append_right notation "mY"=>List.mem_append_left notation "mZ"=>Nat.shiftRight_eq_div_pow notation "nA"=>List.length_map notation "nB"=>List.length_append notation "nC"=>List.map_cons notation "nD"=>Nat.beq_eq notation "nE"=>Nat.mod_lt notation "nF"=>List.getD_eq_getElem?_getD notation "ˉ"=>512 notation "˙"=>256 notation "˚"=>16384 infixl:90 "˂"=>Iff.mp infixl:90 "˃"=>Iff.mpr
notation "³"=> Nat.le_refl
notation "¶"=> Nat.le_max_left
notation "nlt"=> Nat.le_trans
notation "¹"=> Nat.pow_le_pow_right
notation "º"=> Nat.mul_comm
notation "»"=> Nat.add_mul
notation "¼"=> Nat.pow_pos
notation "½"=> Nat.pow_succ
notation "¾"=> Nat.or_lt_two_pow
notation "¿"=> Nat.mul_add
notation "÷"=> Nat.lt_of_le_of_lt
notation "¡"=> Nat.one_mul
notation "nar"=> Nat.and_le_right
notation "nal"=> Nat.and_le_left
notation "nsl"=> Nat.le_succ_of_le
notation "´"=> Bool.eq_false_iff
notation "µ"=> Bool.and_eq_true
notation "²"=> Bool.cond_false
notation "±"=> Bool.cond_true
notation "bot"=> Bool.or_eq_true
notation "bnc"=> Bool.noConfusion
open Lean.Parser.Command in macro "@" n:declId sig:declSig val:declVal:command=>`(theorem $n $sig $val)
macro "~":tactic=>`(tactic|omega) macro "og":tactic=>`(tactic|omega)
macro "\\" t:term:tactic=>`(tactic|exact $t) macro "ex" t:term:tactic=>`(tactic|exact $t)
macro "dc": tactic => `(tactic|decide)
macro "ay" t:term:tactic=> `(tactic|apply $t)
macro "rf" t:term:tactic=> `(tactic|refine $t)
macro "co": tactic => `(tactic|constructor)
macro "bq" h:ident ":" t:term:tactic=> `(tactic|by_cases $h : $t)
macro "," h:ident*:tactic=> `(tactic|intro $h*)
macro "$" h:ident ":" t:term ":=" v:term:tactic=>`(tactic|have $h : $t := $v)
macro "$" h:ident ":=" v:term:tactic=>`(tactic|have $h := $v)
macro "$" ":" t:term ":=" v:term:tactic=>do let th:=Lean.mkIdent `this; `(tactic|have $th:ident : $t := $v)
macro "$" ":=" v:term:tactic=>do let th:=Lean.mkIdent `this; `(tactic|have $th:ident := $v)
syntax (name:=obT2) "." Lean.Parser.Tactic.rcasesPatMed ":" term ":=" term : tactic
macro_rules (kind:=obT2) | `(tactic|.$p : $t := $v)=> `(tactic|obtain $p : $t := $v)
open Lean.Parser.Tactic in macro "uf" t:ident "at" h:locationHyp:tactic=>`(tactic|unfold $t at $h)
macro "ma" x:term:max:term=>`(List.map ae $x)
syntax (name:=obT) "." Lean.Parser.Tactic.rcasesPatMed ":=" term : tactic
macro_rules (kind:=obT) | `(tactic|.$p := $v)=> `(tactic|obtain $p := $v)
macro "uf" t:ident:tactic=> `(tactic|unfold $t)
syntax "!" "[" Lean.Parser.Tactic.simpArg,* "]" : tactic
macro_rules | `(tactic|! [$a,*])=> `(tactic|simp [$a,*])
macro "!":tactic=>`(tactic|simp)
notation "zc"=> Or.inl
notation "zd"=> Or.inr
notation "zg"=> testBit_and
notation "zh"=> testBit_xor
notation "zi"=> testBit_or
notation "zj"=> testBit_lt_two_pow
notation "zk"=> testBit_shiftLeft
notation "zl"=> testBit_add_one
notation "zm"=> testBit_two_pow_sub_one
notation "zn"=> testBit_zero
notation "zo"=> eq_iff_testBit_eq
notation "zp"=> decide_eq_true_eq
notation "zq"=> List.mem_cons_of_mem
notation "zs"=> List.mem_cons
notation "zt"=> List.mem_range
notation "zu"=> List.sum_cons
notation "zv"=> List.length_cons
notation "zw"=> decide
notation "zx"=> testBit_succ
macro ":" t:term:tactic=> `(tactic|show $t)
macro "qz" t:term:tactic=> `(tactic|simpa using $t)
macro "zb": tactic => `(tactic|decide+kernel)
syntax "!" "at" Lean.Parser.Tactic.locationHyp : tactic
macro_rules | `(tactic|! at $h)=> `(tactic|simp at $h)
syntax "!" "[" Lean.Parser.Tactic.simpArg,* "]" "at" Lean.Parser.Tactic.locationHyp : tactic
macro_rules | `(tactic|! [$a,*] at $h)=> `(tactic|simp [$a,*] at $h)
syntax "zz" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules | `(tactic|zz [$a,*])=> `(tactic|dsimp only [$a,*])
syntax "zz" "at" Lean.Parser.Tactic.locationHyp : tactic
macro_rules | `(tactic|zz at $h)=> `(tactic|dsimp only at $h)
macro "zz": tactic => `(tactic|dsimp only)
syntax "uu" (rintroPat)* : tactic
macro_rules | `(tactic|uu $p*)=> `(tactic|rintro $p*)
macro "ef": tactic => `(tactic|exfalso)
syntax "so" "[" Lean.Parser.Tactic.simpArg,* "]" : tactic
macro_rules | `(tactic|so [$a,*])=> `(tactic|simp only [$a,*])
syntax "so" "[" Lean.Parser.Tactic.simpArg,* "]" "at" Lean.Parser.Tactic.locationHyp : tactic
macro_rules | `(tactic|so [$a,*] at $h)=> `(tactic|simp only [$a,*] at $h)
macro "Ω": term => `(by omega)
macro "Δ": term => `(by decide)
notation "ab"=>absurd macro "sb" h:ident*:tactic=>`(tactic|subst $h*) open Lean.Parser.Tactic in syntax "cs" elimTarget,+(inductionAlts)?:tactic macro_rules|`(tactic|cs $t)=>`(tactic|cases $t:elimTarget) macro_rules|`(tactic|cs $t $a:inductionAlts)=>`(tactic|cases $t:elimTarget $a:inductionAlts)
open Lean.Parser.Tactic in syntax "iu" elimTarget,+(" generalizing"(ppSpace colGt term:max)+)?(inductionAlts)?:tactic macro_rules|`(tactic|iu $t)=>`(tactic|induction $t:elimTarget) macro_rules|`(tactic|iu $t $a:inductionAlts)=>`(tactic|induction $t:elimTarget $a:inductionAlts) macro_rules|`(tactic|iu $t generalizing $g* $a:inductionAlts)=>`(tactic|induction $t:elimTarget generalizing $g* $a:inductionAlts)
open Lean.Parser.Tactic in syntax "rc" elimTarget ("with" rcasesPatLo)?:tactic macro_rules|`(tactic|rc $t:elimTarget)=>`(tactic|rcases $t:elimTarget) macro_rules|`(tactic|rc $t:elimTarget with $p:rcasesPatLo)=>`(tactic|rcases $t:elimTarget with $p:rcasesPatLo)
def ka:K->K->K
 |0,_=>0 |n+1,y=>ka n y+(if tb y n then 1 else 0)
§jw(y:K):K:=ka 14 y
def up:K->K->K
 |0,0=>1 |0,_+1=>0 |n+1,0=>up n 0 |n+1,d+1=>up n (d+1)|||(up n d<<<2^n)
def kz:K->K->K
 |0,_=>1 |n+1,j=>if j=n then kz n j else kz n j|||(kz n j<<<2^n)
@rt(y j m:K)(h:j<m):tb (y+2^m) j=tb y j:=by
 rw[mR,mR];$b9:2^m=2^j*2^(m-j):=by rw[<-lG];congr 1;~
 $hpos:0<2^j:=¼ Δ;rw[b9,add_mul_div_left _ _ hpos];$f2:2^(m-j)%2=0:=by obtain⟨t,ht⟩:∃t,m-j=t+1:=⟨m-j-1,by og⟩;rw[ht,½];~
 ![add_mod,f2]
@tj(n y:K):ka n (y+2^n)=ka n y:=by
 iu n generalizing y with
 |zero=>![ka]
 |succ n ih=>
  :ka n (y+2^(n+1))+(if tb (y+2^(n+1)) n then 1 else 0)=ka n y+(if tb y n then 1 else 0);$h1:y+2^(n+1)=(y+2^n)+2^n:=by rw[½];~
  rw[rt y n (n+1) Ω,h1,ih,ih]
@r8(n y:K):ka n y<=n:=by
 iu n with
 |zero=>![ka]
 |succ n ih=>
  :ka n y+(if tb y n then 1 else 0)<=n+1;split<;>~
@mT:∀(n d y:K),2^n<=y->tb (up n d) y=zf
 |0,0,y,hy=>by
   :tb (1:K) y=zf;$h2:2<=2^y:=by calc 2=2^1:=ρ
    _<=2^y:=¹ Δ hy
   ex zj Ω
 |0,_+1,y,_=>by:tb (0:K) y=zf;!
 |n+1,0,y,hy=>mT n 0 y (by $:2^n<=2^(n+1):=¹ Δ Ω;og)
 |n+1,d+1,y,hy=>by
   :tb (up n (d+1)|||(up n d<<<2^n)) y=zf;rw[zi,zk];$h1:tb (up n (d+1)) y=zf:=mT n (d+1) y (by $:2^n<=2^(n+1):=¹ Δ Ω;og);$h2:tb (up n d) (y-2^n)=zf:=mT n d (y-2^n) (by rw[½]at hy;og);![h1,h2]
@ni:∀(n j y:K),2^n<=y->tb (kz n j) y=zf
 |0,_,y,hy=>by
   :tb (1:K) y=zf;$h2:2<=2^y:=by calc 2=2^1:=ρ
    _<=2^y:=¹ Δ hy
   ex zj Ω
 |n+1,j,y,hy=>by
   :tb (if j=n then kz n j else kz n j|||(kz n j<<<2^n)) y=zf;$D:2^n<=y:=by $:2^n<=2^(n+1):=¹ Δ Ω;~
   bq hj:j=n
   · sb hj;rw[mV ρ];\ni j j y D
   · rw[mU hj,zi,zk];$h2:tb (kz n j) (y-2^n)=zf:=ni n j (y-2^n) (by rw[½]at hy;og);![ni n j y D,h2]
@m0:∀(n d y:K),y<2^n->tb (up n d) y=zw (ka n y=d)
 |0,0,y,hy=>by
   $:y=0:=by~
   sb this;rfl
 |0,_+1,y,hy=>by
   $:y=0:=by~
   sb this;![up,ka]
 |n+1,0,y,hy=>by
   :tb (up n 0) y=zw (ka n y+(if tb y n then 1 else 0)=0);bq C:y<2^n
   · rw[m0 n 0 y C,zj C];!
   · rw[mT n 0 y (lB C),testBit_of_two_pow_le_and_two_pow_add_one_gt (lB C) hy]
     !
 |n+1,d+1,y,hy=>by
   :tb (up n (d+1)|||(up n d<<<2^n)) y=zw (ka n y+(if tb y n then 1 else 0)=d+1);rw[zi,zk];bq C:y<2^n
   · rw[m0 n (d+1) y C,zj C];![Nat.not_le.mpr C]
   · $D:2^n<=y:=lB C;$A:y-2^n<2^n:=by rw[½]at hy;~
     rw[mT n (d+1) y D,m0 n d (y-2^n) A,testBit_of_two_pow_le_and_two_pow_add_one_gt D hy];$η:ka n y=ka n (y-2^n):=by $h:=tj n (y-2^n);rwa[show y-2^n+2^n=y by og]at h
     ![D,η]
@ox:∀(n j y:K),n<=j->y<2^n->tb (kz n j) y=ze
 |0,_,y,_,hy=>by
   $:y=0:=by~
   sb this;:tb (1:K) 0=ze;rfl
 |n+1,j,y,hj,hy=>by
   :tb (if j=n then kz n j else kz n j|||(kz n j<<<2^n)) y=ze;rw[mU Ω,zi,zk];bq C:y<2^n
   · ![ox n j y Ω C]
   · $D:2^n<=y:=lB C;$A:y-2^n<2^n:=by rw[½]at hy;~
     ![D,ox n j (y-2^n) Ω A]
@nh:∀(n j y:K),y<2^n->j<n->tb (kz n j) y=!tb y j
 |0,j,y,_,hj=>by~
 |n+1,j,y,hy,hj=>by
   :tb (if j=n then kz n j else kz n j|||(kz n j<<<2^n)) y=!tb y j;bq C:y<2^n
   · bq hjn:j=n
     · sb hjn;rw[mV ρ,ox j j y (³ j) C,zj C];rfl
     · rw[mU hjn,zi,zk,nh n j y C Ω];![Nat.not_le.mpr C]
   · $D:2^n<=y:=lB C;$A:y-2^n<2^n:=by rw[½]at hy;~
     bq hjn:j=n
     · sb hjn;rw[mV ρ,ni j j y D,testBit_of_two_pow_le_and_two_pow_add_one_gt D hy];rfl
     · rw[mU hjn,zi,zk,ni n j y D,nh n j (y-2^n) A Ω];$hbit:tb (y-2^n) j=tb y j:=by
        $h:=rt (y-2^n) j n Ω;rw[show y-2^n+2^n=y by og]at h;\h.symm
       ![D,hbit]
@r9(y:K)(hy:y<˚):tb al y=ze:=by:tb ((1<<<˚)-1:K) y=ze;rw[shiftLeft_eq,¡,zm];![hy]
def n6:K->K
 |0=>w0|1=>w1|2=>w2|3=>w3|4=>w4|5=>w5 |6=>w6|7=>w7|8=>w8|9=>w9|10=>nk|11=>na |12=>nq|13=>nl|14=>n8|_=>0
def kk:K->K
 |0=>z0|1=>z1|2=>z2|3=>z3|4=>z4|5=>z5 |6=>z6|7=>z7|8=>z8|9=>z9|10=>ll|11=>lf |12=>la|13=>kx|_=>0
@pv:∀d,d<=14->n6 d=up 14 d
 |0,_=>by zb
 |1,_=>by zb
 |2,_=>by zb
 |3,_=>by zb
 |4,_=>by zb
 |5,_=>by zb
 |6,_=>by zb
 |7,_=>by zb
 |8,_=>by zb
 |9,_=>by zb
 |10,_=>by zb
 |11,_=>by zb
 |12,_=>by zb
 |13,_=>by zb
 |14,_=>by zb
 |_+15,h=>by~
@lN(d y:K)(hd:d<=14)(hy:y<˚):tb (n6 d) y=zw (jw y=d):=by rw[pv d hd];\m0 14 d y Ω
@uo:∀j,j<14->kk j=kz 14 j
 |0,_=>by zb
 |1,_=>by zb
 |2,_=>by zb
 |3,_=>by zb
 |4,_=>by zb
 |5,_=>by zb
 |6,_=>by zb
 |7,_=>by zb
 |8,_=>by zb
 |9,_=>by zb
 |10,_=>by zb
 |11,_=>by zb
 |12,_=>by zb
 |13,_=>by zb
 |_+14,h=>by~
@lc(j y:K)(hj:j<14)(hy:y<˚):tb (kk j) y=!tb y j:=by rw[uo j hj];\nh 14 j y Ω hj
@v0:w4=up 14 4:=pv 4 Ω
@u3(y:K)(hy:y<˚):tb w0 y=zw (jw y=0):=lN 0 y Ω hy
@sz(y:K)(hy:y<˚):tb w1 y=zw (jw y=1):=lN 1 y Ω hy
@vl(y:K)(hy:y<˚):tb w2 y=zw (jw y=2):=lN 2 y Ω hy
@tB(y:K)(hy:y<˚):tb w3 y=zw (jw y=3):=lN 3 y Ω hy
@rz(y:K)(hy:y<˚):tb w4 y=zw (jw y=4):=lN 4 y Ω hy
@vu(y:K)(hy:y<˚):tb w5 y=zw (jw y=5):=lN 5 y Ω hy
@sr(y:K)(hy:y<˚):tb w6 y=zw (jw y=6):=lN 6 y Ω hy
@tw(y:K)(hy:y<˚):tb w7 y=zw (jw y=7):=lN 7 y Ω hy
@uk(y:K)(hy:y<˚):tb w8 y=zw (jw y=8):=lN 8 y Ω hy
@ty(y:K)(hy:y<˚):tb w9 y=zw (jw y=9):=lN 9 y Ω hy
@ue(y:K)(hy:y<˚):tb nk y=zw (jw y=10):=lN 10 y Ω hy
@sp(y:K)(hy:y<˚):tb na y=zw (jw y=11):=lN 11 y Ω hy
@u6(y:K)(hy:y<˚):tb nq y=zw (jw y=12):=lN 12 y Ω hy
@vz(y:K)(hy:y<˚):tb nl y=zw (jw y=13):=lN 13 y Ω hy
@u1(y:K)(hy:y<˚):tb n8 y=zw (jw y=14):=lN 14 y Ω hy
@xj(y:K)(hy:y<˚):tb z0 y=!tb y 0:=lc 0 y Ω hy
@xm(y:K)(hy:y<˚):tb z1 y=!tb y 1:=lc 1 y Ω hy
@wn(y:K)(hy:y<˚):tb z2 y=!tb y 2:=lc 2 y Ω hy
@wr(y:K)(hy:y<˚):tb z3 y=!tb y 3:=lc 3 y Ω hy
@wy(y:K)(hy:y<˚):tb z4 y=!tb y 4:=lc 4 y Ω hy
@ya(y:K)(hy:y<˚):tb z5 y=!tb y 5:=lc 5 y Ω hy
@wb(y:K)(hy:y<˚):tb z6 y=!tb y 6:=lc 6 y Ω hy
@yg(y:K)(hy:y<˚):tb z7 y=!tb y 7:=lc 7 y Ω hy
@wm(y:K)(hy:y<˚):tb z8 y=!tb y 8:=lc 8 y Ω hy
@wc(y:K)(hy:y<˚):tb z9 y=!tb y 9:=lc 9 y Ω hy
@wt(y:K)(hy:y<˚):tb ll y=!tb y 10:=lc 10 y Ω hy
@ww(y:K)(hy:y<˚):tb lf y=!tb y 11:=lc 11 y Ω hy
@x6(y:K)(hy:y<˚):tb la y=!tb y 12:=lc 12 y Ω hy
@xx(y:K)(hy:y<˚):tb kx y=!tb y 13:=lc 13 y Ω hy
@n4(k:K):tb (1:K) k=zw (k=0):=by
 cs k with
 |zero=>rfl
 |succ k=>
  rw[zj (show 1<2^(k+1) by
   $h:2<=2^(k+1):=by calc 2=2^1:=ρ
    _<=2^(k+1):=¹ Δ Ω
   og)]
  !
@ug(w y:K):(1<<<y)&&&w=if tb w y then 1<<<y else 0:=by
 ay (zo).mpr;,i;bq hi:i=y
 · sb hi;![zg,zk,n4];cs tb w i<;>!
 · $hdec:(zw (y<=i)&&zw (i-y=0))=zf:=by
    bq hle:y<=i
    · ![hle,show i-y≠0 by og]
    · ![hle]
   rw[zg,zk,n4,hdec];cs hw:tb w y<;>![hw,zk,n4,hdec]
@re(w y:K):eq ((1<<<y)&&&w) 0=!tb w y:=by
 rw[ug];bq hw:tb w y
 · so[hw,if_true,shiftLeft_eq,¡];$h:0<2^y:=¼ Δ;ay (´).mpr;,hbeq;rw[nD]at hbeq;~
 · ![hw]
@vi(y:K)(hy:y<˚):jz (1<<<y)=jw y:=by
 $hp:jw y<=14:=r8 14 y;$b6:jw y=0\/jw y=1\/jw y=2\/jw y=3\/jw y=4\/jw y=5\/jw y=6\/jw y=7\/jw y=8\/jw y=9\/jw y=10\/jw y=11\/jw y=12\/jw y=13\/jw y=14:=by~
 rc b6 with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h<;>![jz,re,u3 y hy,sz y hy,vl y hy,tB y hy,rz y hy,vu y hy,sr y hy,tw y hy,uk y hy,ty y hy,ue y hy,sp y hy,u6 y hy,vz y hy,u1 y hy,h]
@wz{a b:K}(h:a≠b):∃j,tb a j≠tb b j:=by
 bq hc:∃j,tb a j≠tb b j
 · \hc
 · ef;ay h;ay (zo).mpr;,i;bq hi:tb a i=tb b i
   · \hi
   · \ab ⟨i,hi⟩ hc
def my(b:K):LN->K->K
 |[],q=>q
 |j::js,q=>
   my b js (cond (eq (b&&&kk j) 0) q (q&&&kk j))
@qq(b:K):my b [0,1,2,3,4,5,6,7,8,9,10,11,12,13] w4=cf b:=ρ
@q3(x y:K)(hx:x<˚)(hy:y<˚):∀(js:LN) (q:K),(∀j∈js,j<14)->tb (my (1<<<y) js q) x=(tb q x&&zw (∀j∈js,tb y j=zf->tb x j=zf))
 |[],q,_=>by ![my]
 |j::js,q,hjs=>by
   $hj:j<14:=hjs j (by !);$hjs':∀j∈js,j<14:=λk hk=>hjs k (by ![hk]);:tb (my (1<<<y) js (cond (eq ((1<<<y)&&&kk j) 0) q (q&&&kk j))) x=_;rw[q3 x y hx hy js _ hjs',re,lc j y hj hy];bq B:tb y j
   · ![B]
   · $hyjf:tb y j=zf:=(´).mpr B;![hyjf,zg,lc j x hj hx];\Bool.and_assoc _ _ _
@rx(x y:K)(hx:x<˚)(hy:y<˚):tb (cf (1<<<y)) x=zw (jw x=4&x&&&y=x):=by
 rw[<-qq,q3 x y hx hy _ w4 (by ,j hj;!at hj;og),rz x hx];$hiff:(∀j∈[0,1,2,3,4,5,6,7,8,9,10,11,12,13],tb y j=zf->tb x j=zf)↔x&&&y=x:=by
  co
  · ,h;ay (zo).mpr;,j;rw[zg];bq hj:j<14
    · bq B:tb y j
      · ![B]
      · $hyjf:tb y j=zf:=(´).mpr B;$hxjf:=h j (by !;og) hyjf;![hyjf,hxjf]
    · $hxf:tb x j=zf:=zj (by
        calc x<˚:=hx
        _=2^14:=ρ
        _<=2^j:=¹ Δ Ω)
      ![hxf]
  · intro h j _ B;bq hxj:tb x j
    · ef;$:=congrArg (λa=>tb a j) h;![zg,hxj,B]at this
    · \(´).mpr hxj
 ay Bool.eq_iff_iff.mpr;so[µ,zp];co
 · uu ⟨h1,hP⟩;\⟨h1,hiff˂hP⟩
 · uu ⟨h1,hxy⟩;\⟨h1,hiff˃hxy⟩
@ss(p y:K)(hy:y<˚):tb (al^^^((1<<<p)-1)) y=zw (p<=y):=by
 rw[zh,r9 y hy,shiftLeft_eq,¡,zm];bq h:p<=y
 · ![h,show ¬y<p by og]
 · ![h,show y<p by og]
§lk(lo hi au p d:K):K:=be ble lo d&&ble d hi§be eq au d§n6 d&&&(al^^^((1<<<p)-1))§n6 d §0
@lq(lo hi au p d y:K)(hd:d<=14)(hy:y<˚):tb (lk lo hi au p d) y=zw (lo<=d&d<=hi&(d=au->p<=y)&jw y=d):=by uf lk;bq h1:lo<=d<;>bq h2:d<=hi<;>bq h3:au=d<;>bq h4:jw y=d<;>![h1,h2,h3,h4,zg,lN d y hd hy,ss p y hy]<;>~
@vn(lo hi au p y:K)(hy:y<˚):tb (ch lo hi au (1<<<p)) y=zw (lo<=jw y&jw y<=hi&(jw y=au->p<=y)):=by
 $hp:jw y<=14:=r8 14 y;:tb (lk lo hi au p 0|||lk lo hi au p 1||| lk lo hi au p 2|||lk lo hi au p 3||| lk lo hi au p 4|||lk lo hi au p 5||| lk lo hi au p 6|||lk lo hi au p 7||| lk lo hi au p 8|||lk lo hi au p 9||| lk lo hi au p 10|||lk lo hi au p 11||| lk lo hi au p 12|||lk lo hi au p 13||| lk lo hi au p 14) y=_;so[zi,lq lo hi au p 0 y Ω hy,lq lo hi au p 1 y Ω hy,lq lo hi au p 2 y Ω hy,lq lo hi au p 3 y Ω hy,lq lo hi au p 4 y Ω hy,lq lo hi au p 5 y Ω hy,lq lo hi au p 6 y Ω hy,lq lo hi au p 7 y Ω hy,lq lo hi au p 8 y Ω hy,lq lo hi au p 9 y Ω hy,lq lo hi au p 10 y Ω hy,lq lo hi au p 11 y Ω hy,lq lo hi au p 12 y Ω hy,lq lo hi au p 13 y Ω hy,lq lo hi au p 14 y Ω hy];$b6:jw y=0\/jw y=1\/jw y=2\/jw y=3\/jw y=4\/jw y=5\/jw y=6\/jw y=7\/jw y=8\/jw y=9\/jw y=10\/jw y=11\/jw y=12\/jw y=13\/jw y=14:=by~
 rc b6 with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h<;>![h]
def jx:LN->K
 |[]=>0 |d::ds=>d+jx ds
def mr:LN->K
 |[]=>0 |d::ds=>d*(d-1)+mr ds
@u2(d q:K):2*q*d<=d*(d-1)+q*(q+1):=by
 bq h:d<=q
 · .⟨t,rfl⟩:=Nat.le.dest h;cs d with
   |zero=>!
   |succ d=>
    $hc:d*t=t*d:=º d t;![¿,»,mul_succ,succ_mul];~
 · .⟨t,ht⟩:=Nat.le.dest (Nat.le_of_not_le h);obtain⟨t,rfl⟩:∃t,d=q+t+1:=⟨t-1,by og⟩;$hc:q*t=t*q:=º q t;![¿,»,mul_succ,succ_mul];~
@qp(q:K):∀ds:LN,2*q*jx ds<=mr ds+ln ds*(q*(q+1))
 |[]=>by ![jx,mr]
 |d::ds=>by $ih:=qp q ds;$hd:=u2 d q;simp[jx,mr,¿,»]at*;~
§lj(w:K):K:=14*(w/14)*(w/14-1)+2*(w/14)*(w%14)
@td:lj 93=528&lj 100=616&lj 107=714&lj 115=832&lj 123=960&lj 130=1080:=by dc
