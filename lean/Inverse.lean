/-
Price comparisons, error budgets and separation. The field norm,
Taylor estimates and geometric reductions are supplied separately.
-/
namespace Inverse

theorem gap (a : Int) (j : a%2=1) (h : 0≤a) :
    a=1 ∨ 3≤a := by omega

open Std Lean.Grind
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

theorem sq (x : R) : 0≤x*x := by
  by_cases h : 0≤x
  · have := OrderedRing.mul_le_mul_of_nonneg_right h h
    grind
  · have a : 0≤-x := by grind
    have := OrderedRing.mul_le_mul_of_nonneg_right a a
    grind

theorem weights (p q w b a : R) (u : 0≤p) (v : 0≤q) (h : p+q=1)
    (j : a≤w) (k : a≤b) : a≤p*w+q*b := by
  have := OrderedRing.mul_le_mul_of_nonneg_left j u
  have := OrderedRing.mul_le_mul_of_nonneg_left k v
  have : (p+q)*a=1*a := by rw [h]
  grind

theorem two (p q r s : R) (h : 0≤q) (k : s*(1+q)=p) :
    p*r/2-(1+q)*r*r/4≤p*s/4 := by
  have := OrderedRing.mul_le_mul_of_nonneg_left (sq (r-s)) (show 0≤1+q by grind)
  rw [← k]
  grind

theorem twoCosts (p q s l r a b : R)
    (u : 0≤p) (v : 0≤q) (h : a*(1+q)=p*s) (j : b*(1+p)=q*s) :
    -(s*s+(1+q)*l*l+(1+p)*r*r)/4+(p*s*l+q*s*r)/2≤
      -s*s/4+(p*s*a+q*s*b)/4 := by
  have := two (p*s) q l a v h
  have := two (q*s) p r b u j
  grind

theorem middle (p q x y i j a m u n : R)
    (h : x+y=(m*m-a*a)/2-u)
    (k : 0≤y) (r : p≤q) (s : n+p*u-i*a≤j) :
    n-p*x-q*y≤j+i*a+p*(a*a-m*m)/2 := by
  have := OrderedRing.mul_le_mul_of_nonneg_right r k
  have : p*(x+y)=p*((m*m-a*a)/2-u) := by rw [h]
  grind

theorem shift (m g u p q a c v : R) :
    -(p*a+q*c)*(m-g/3)+p*((m+u-g/3)*(m+u-g/3)-(m-g/3)*(m-g/3))/2+
        v*(m+u-g/3)=
      -(p*a+q*c)*m+p*((m+u)*(m+u)-m*m)/2+
        v*(m+u)+g*(p*a+q*c-p*u-v)/3 := by grind

theorem dot (a b x : R)
    (h : x*x≤a) (j : b≤2*x) :
    -a/200+b/6≤12-a/400 := by
  have := sq (3*x-200)
  grind

theorem largerGap (d n x g : R) (h : 3/2≤g) (u : 0≤x) (a : 100*x≤d*n/48) :
    -g*d*n/12+50*g*x≤-d*n/24-x := by
  have := OrderedRing.mul_le_mul_of_nonneg_right h (show 0≤d*n/12-50*x by grind)
  grind

theorem halfGap (d n y e k r : R)
    (a : 0≤e) (b : 0≤k)
    (i : r≤12-y/400) (v : 0≤y) :
    -d*n/24-k*e+r≤-d*n/24+12 := by
  have := OrderedRing.mul_le_mul_of_nonneg_right b a
  grind

theorem firstBranch (k e a : R) (h : a≤e) (s : 0≤k) :
    -k*e≤-k*a := by
  have := OrderedRing.mul_le_mul_of_nonneg_left h s
  grind

theorem secondBranch (k m e a : R) (j : 0≤e) (v : e≤a)
    (p : 0≤m) (q : k≤m*a) :
    m*(e*e-a*a)-k*e≤-k*a := by
  have := OrderedRing.mul_le_mul_of_nonneg_right q (show 0≤a-e by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_right
    (OrderedRing.mul_le_mul_of_nonneg_left j p) (show 0≤a-e by grind)
  grind

theorem taylor (x y a b c m u : R)
    (r : c*x*x≤a*x*x+16*b*x+128) (s : m*y*y≤u*y*y+1280) :
    c*x*x+m*y*y≤a*x*x+16*b*x+u*y*y+1408 := by grind

theorem linearError (x e a b : R) (u : 0≤e) (v : e≤x)
    (h : (a-b)*x≤160) :
    a*e≤b*e+160 := by
  by_cases y : 0≤a-b
  · have := OrderedRing.mul_le_mul_of_nonneg_left v y
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_right (show a-b≤0 by grind) u
    grind

theorem total (x y : R) (h : y≤x+169041+12+128+1280+160) :
    y≤x+171000 := by grind

theorem kernel (p q w b : R) (s : p+q=1)
    (h : p*w+q*b=0) (j : b-w=1/12) :
    w+1/24= -(q-p)/24 ∧ b-1/24= -(q-p)/24 := by
  rw [show q=1-p by grind,show b=w+1/12 by grind] at h
  grind

theorem combine (p q a b e z : R) (s : p+q=1)
    (u : 0≤p) (v : 0≤q)
    (j : a-b≤e) (k : b-a≤e)
    (h : z≤p*a+q*b) : z-e≤a ∧ z-e≤b := by
  have y := OrderedRing.mul_le_mul_of_nonneg_left j u
  have w := OrderedRing.mul_le_mul_of_nonneg_left k v
  have := OrderedRing.mul_le_mul_of_nonneg_right (show q≤1 by grind) (show 0≤e by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_right (show p≤1 by grind) (show 0≤e by grind)
  have : (p+q)*a=1*a := by rw [s]
  have : (p+q)*b=1*b := by rw [s]
  grind

theorem sizeReduced (m a b : R) (p : 0≤a)
    (u : -1/2≤m ∧ m≤1/2) (h : (3/4-m*m)*a≤b) : a/2≤b := by
  have v := OrderedRing.mul_le_mul_of_nonneg_right (show 0≤1/2-m by grind)
      (show 0≤1/2+m by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_right (show 1/2≤3/4-m*m by grind) p
  grind

theorem balanceExponent {R : Type u} [Field R] (x h y : R) (a : x=h^7) (b : y*h^5=1) : x*y=h^2 := by
  rw [a]
  have : h^2*(y*h^5)=h^2*1 := by rw [b]
  grind

theorem embedding (a b c : R) (q : 0≤b)
    (k : 1≤a*b) (j : a≤c) : 1≤c*b := by
  have := OrderedRing.mul_le_mul_of_nonneg_right j q
  grind

/- Quantitative inverse and separation of the projections. -/

theorem sameResidue (n m a b : Int)
    (q : 12*a-13*n-6 = 12*b-13*m-6) : n%12=m%12 := by omega

theorem oneInSix (n i j : Nat) (a : i<6) (b : j<6)
    (h : (n+2*i)%12=(n+2*j)%12) : i=j := by omega

theorem allButOne (n : Nat) (close : Nat → Prop)
    (h : ∀ i j, i<6 → j<6 → close (n+2*i) → close (n+2*j) →
      (n+2*i)%12=(n+2*j)%12) :
    ∃ k, k<6 ∧ ∀ i, i<6 → i≠k → ¬close (n+2*i) := by
  by_cases y : ∃ i, i<6 ∧ close (n+2*i)
  · obtain ⟨k, a, b⟩ := y
    exact ⟨k, a, fun i u v w => v (oneInSix n i k u a (h i k u a w b))⟩
  · exact ⟨0, by decide, fun i u _ w => y ⟨i, u, w⟩⟩

theorem sumGain (x y c : Int) (h : x≤y) :
    (y-x)+(c-y)=c-x ∧ 0≤y-x := by omega

theorem shiftPair (x y : Int) :
    2*(y-x)=(2*y-1)-(2*x-1) := by omega

theorem cellParity (x v : Int) : (2*x+1+v)%2≠v%2 := by omega

theorem coarse (u z k l : R) (q : 0≤u) (a : 1/20≤k) (b : 1/25≤l)
    (h : 0≤z → k*z≤u) (g : z≤0 → l*(-z)≤u) : -25*u≤z ∧ z≤25*u := by
  by_cases v : 0≤z
  · have := OrderedRing.mul_le_mul_of_nonneg_right a v
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_right b (show 0≤-z by grind)
    grind

theorem variation (z m t : R) (a : 42/1000≤m) (b : 288/1000≤t) :
    z*z/25000 ≤ m*t*z*z/200-(1/2+5*(15/100)*(15/100))*z*z/40000 := by
  have := OrderedRing.mul_le_mul_of_nonneg_right a (show 0≤t by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_right
    (show 12/1000≤m*t by grind) (sq z)
  have := sq z
  grind

theorem adaptive (z h : R) (n : 0≤h)
    (a : z*z/25000≤h+169053+z/16 ∨ z*z/25000≤h+169053-z/16) :
    z*z ≤ 40000*(h+200000) := by
  have := sq (z-2500)
  have := sq (z+2500)
  grind

theorem starCost (z h k r : R) (s : z*z≤40000*(h+200000))
    (a : 0≤k) (b : k≤54/1000) (n : 0≤h)
    (u : r/400≤h+169053-k*z) :
    r≤900*(h+200000) := by
  have := sq (z+20000)
  have v : -z≤h+210000 := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left v a
  have := OrderedRing.mul_le_mul_of_nonneg_right b (show 0≤h+210000 by grind)
  grind

theorem column (z m : R) (a : z*z≤4*m) : 13*z≤m/2000+338000 := by
  have := sq (z-52000)
  grind

theorem retained (u x a b c s l r e p k w z j : R)
    (hu : 200000≤u) (he : 0≤e) (hv : z*z≤4*b)
    (h : k+74/10000≤p)
    (f : x+a+b+c+s/2+(l+r)/2+p*e+w/4-j≤2*u)
    (g : j≤86*x/100+s/2+999*b/1000+13*z+(k+7/1000)*e+40) :
    14*x/100+a+b/2000+c+(l+r)/2+e/2500+w/4≤4*u := by
  have := column z b hv
  have := OrderedRing.mul_le_mul_of_nonneg_right h he
  grind

theorem moments (u x a b c l r e w : R)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hl : 0≤l) (hr : 0≤r) (he : 0≤e) (hw : 0≤w)
    (h : 14*x/100+a+b/2000+c+(l+r)/2+e/2500+w/4≤4*u) :
    x≤29*u ∧ a≤4*u ∧ b≤8000*u ∧ c≤4*u ∧ l≤8*u ∧ r≤8*u ∧
      e≤10000*u ∧ w≤16*u := by grind

theorem sumOfExcess (x b s y z : R) (a : y=x+b) (c : z=s/2+2*b) :
    y+z=x+3*b+s/2 := by grind

theorem recover (u x b s q j loss : R)
    (hu : 200000≤u) (hx : 0≤x) (hb : 0≤b) (hs : 0≤s)
    (hq : q≤575/1000) (v : b≤8000*u)
    (h : x+b+s/2-j≤2*u)
    (g : j≤q*(x+3*b+s/2)+40-loss) :
    loss+s/5≤6000*u := by
  have := OrderedRing.mul_le_mul_of_nonneg_right hq (show 0≤x+3*b+s/2 by grind)
  grind

theorem distanceBudget (s loss v u : R) (a : 0≤s) (b : 0≤v)
    (h : loss+s/5≤6000*u) (j : v≤8*loss) :
    s≤30000*u ∧ v≤48000*u := by grind


theorem switches (v f p q l d i j k : R)
    (a : p*i=l) (b : d*j=l) (c : (2*p-q)*k=q*f-2*l) (h : d=q-p) :
    l+p*v=p*(v+i) ∧ l+p*v-q*v=d*(j-v) ∧
    l+p*v-q*(v+f)/2=(p-q/2)*(v-k) ∧
    l+p*(v-f)/2=p*(v+i)/2-p*(f-i)/2 := by grind

theorem negativeBranch (v f p l i : R)
    (h : l=p*i) (a : 0≤p) (b : i≤f) :
    l+p*(v-f)/2 ≤ p*(v+i)/2 := by
  have := OrderedRing.mul_le_mul_of_nonneg_left b a
  grind

theorem wrongBit (s d c : R) (p : 1/8≤c) (q : 0≤d)
    (a : c*d≤s) : d≤8*s := by
  have := OrderedRing.mul_le_mul_of_nonneg_right p q
  grind

theorem smallWindow (x y v e u : R) (a : -8000*u≤x)
    (b : x+y≤ -e+30100*u) (c : v=y-x) :
    v≤ -e+46100*u := by grind

theorem packing (u a x y z : R) (p : x-u*a=y) (q : z-u*a≤y)
    (r : 0≤z-u*a) : 0≤x-z ∧ x-z≤y := by grind

theorem countConstant {R : Type u} [Field R] (u i j k : R) :
    ((u+i)*(u+i)/2-1/8)-((u-j)*(u-j)/2-1/8)+((u-k)*(u-k)/2-1/8)=
      ((u+i)*(u+i)-(u-j)*(u-j)+(u-k)*(u-k))/2-1/8 := by grind

theorem rayShift (a b p q k g : R) (u : p+q=1)
    (h : p*a+q*b= -k) (v : a-b=g) :
    a=q*g-k ∧ b= -p*g-k := by
  have : (p+q)*a=1*a := by rw [u]
  have : (p+q)*b=1*b := by rw [u]
  rw [← v]
  grind

theorem radial (a b r : R) (h : r*r*(b-a)=1/12) :
    6*r*(r*(2*a-2*b))= -1 := by grind

theorem whiteBound (w b u p : R) (s : 0≤u)
    (a : 2/5≤p) (c : p≤1)
    (h : -u≤b) (j : p*w+(1-p)*b+u≤2*u) :
    w≤5*u := by
  have := OrderedRing.mul_le_mul_of_nonneg_left h (show 0≤1-p by grind)
  by_cases d : 0≤w
  · have := OrderedRing.mul_le_mul_of_nonneg_right a d
    have := OrderedRing.mul_le_mul_of_nonneg_right a s
    grind
  · grind

-- Subtract the packed counts. The two residual forms have coefficient
-- sums ≤207, and each phase term is bounded by three squared offsets.
theorem projected (u a y f₁ f₂ q₁ q₂ : R) (s : 1≤u) (q : 14/100≤a)
    (h₁ : -207*5000^2*u≤f₁ ∧ f₁≤207*5000^2*u)
    (h₂ : -207*5000^2*u≤f₂ ∧ f₂≤207*5000^2*u)
    (p₁ : -3*2500^2*u≤q₁ ∧ q₁≤3*2500^2*u)
    (p₂ : -3*2500^2*u≤q₂ ∧ q₂≤3*2500^2*u)
    (k : -6100000*u≤a*y+f₁-f₂+1/8-q₁+q₂ ∧
      a*y+f₁-f₂+1/8-q₁+q₂≤6100000*u) :
    -10^12*u≤y ∧ y≤10^12*u := by
  by_cases g : 0≤y
  · have := OrderedRing.mul_le_mul_of_nonneg_right q g
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_right q (show 0≤-y by grind)
    grind

theorem tuned (r x t h : R) (q : 6*r*t= -1) (v : x= -6*r*h) :
    h-x*t=0 := by
  have : 6*r*t*h= -1*h := by rw [q]
  rw [v]
  grind

theorem width {R : Type u} [Field R] (x y : R) :
    (x-y)*(x+y)=x*x-y*y := by grind


theorem spacing (n d a f : R)
    (k : 0≤a) (q : d≤3000000)
    (v : 0≤n) (w : n≤800000000000000000000000000000*f)
    (e : 55830044015198208≤d*a*n) :
    1≤100000000000000000000*a*f := by
  have m := OrderedRing.mul_le_mul_of_nonneg_right q
    (show 0≤a*n by
      have := OrderedRing.mul_le_mul_of_nonneg_left v k
      grind)
  have := OrderedRing.mul_le_mul_of_nonneg_left w k
  grind

theorem projectionGap (r s e x y t : R) (a : 0≤r) (b : 0≤x)
    (c : 1≤t ∧ t≤2)
    (h : s= -t*x+y-e)
    (u : 10^51*y≤r ∧ -r≤10^51*y)
    (v : 10^51*e≤r ∧ -r≤10^51*e)
    (q : 2*10^49*x≤r) :
    10^48*s≤r/2 ∧ -r/2≤10^48*s := by
  have := OrderedRing.mul_le_mul_of_nonneg_right c.1 b
  have := OrderedRing.mul_le_mul_of_nonneg_right c.2 b
  grind

theorem sameProjection (n m a b : Int) (r s : R)
    (q : 0<r)
    (p : 10^48*s≤r/2 ∧ -r/2≤10^48*s)
    (h : 12*a-13*n-6=12*b-13*m-6 ∧ s=0 ∨
         r≤10^48*s ∨ 10^48*s≤ -r) :
    n%12=m%12 ∧ s=0 := by
  have k : 12*a-13*n-6=12*b-13*m-6 ∧ s=0 := by grind
  exact ⟨sameResidue n m a b k.1, k.2⟩

theorem diameter (x s a b h : R) (n : 0≤x)
    (u : 1≤s) (v : x*s=a-b)
    (p : a≤10^12*h) (q : -10^12*h≤b) : x≤2*10^12*h := by
  have := OrderedRing.mul_le_mul_of_nonneg_left u n
  grind

theorem cluster (x y v h w : R) (n : 0≤x) (a : x≤2*10^12*v)
    (b : y≤3*w) (q : v*w≤h) (c : 0≤h) (hw : 0≤w) :
    x*y≤10^13*h := by
  have := OrderedRing.mul_le_mul_of_nonneg_left b n
  have := OrderedRing.mul_le_mul_of_nonneg_right a hw
  grind

theorem oneLarge (E : Nat → R) (n : Nat) (h : R)
    (rule : E n≤h → E (n+2)≤h → n%12=(n+2)%12) :
    h<E n ∨ h<E (n+2) := by
  have v : n%12≠(n+2)%12 := by omega
  grind

end Inverse
