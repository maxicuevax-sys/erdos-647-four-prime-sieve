import Audit647
import Compare647
namespace FourPrime647
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

def firstHit (r : ℕ) := rows.find? (hit r)
def shifts := [36,45,84,108,130,132,168,220]
def byShift (s : ℕ) :=
  (removed.filter fun r => (firstHit r).any fun w => w.s == s).length

theorem breakdown : shifts.map byShift = [5,9,5,4,1,4,28,1] := by decide +kernel

def witnessLine (r : ℕ) : String :=
  match firstHit r with
  | none => "missing witness"
  | some w => s!"{r},{w.s},{w.h},{w.d}"

def rowLine (w : Row) := s!"{w.s},{w.h},{w.d},{w.t},{w.count}"
def line (s : String) := s.toList ++ ['\n']

theorem files :
    (include_str "survivors.csv").toList = "n_mod_215441\n".toList ++ live.flatMap csvNat ∧
    (include_str "removed.csv").toList =
      "n_mod_215441,shift,h,d\n".toList ++ removed.flatMap (line ∘ witnessLine) ∧
    (include_str "rules.csv").toList =
      "shift,h,d,tau_d,newly_excluded\n".toList ++ rows.flatMap (line ∘ rowLine) :=
  ⟨csv, by decide +kernel⟩

-- Count set bits by separating the 18 possible offsets within base 2^18 digits.
-- Each lane has at most 11969 ones, so its digit sum is below 2^18 - 1.
def laneMask : ℕ := ((1 <<< (18*11969))-1) / 262143
def pop (x : ℕ) := ((List.range 18).map fun i =>
    ((x >>> i) &&& laneMask) % 262143).sum

def countsOK : List Row → ℕ → Bool
  | [], rs => rs == B
  | w :: ws, rs =>
    let dead := rs &&& stripe w.s w.h
    pop dead == w.count && countsOK ws (rs ^^^ dead)

theorem rule_file : countsOK rows ones = true ∧ pairs.length = 41 ∧ pairs.Nodup ∧
    mask < 2^(41*667) := by decide +kernel

-- Recompute the auxiliary table in Section 2 in the order used in the note.
def stages : List (ℕ × ℕ) :=
  [(1,2),(2,3),(6,2),(12,5),(60,2),(120,3),(360,7),(2520,11),(27720,13)]

def leastShift (m r : ℕ) : ℕ :=
  ((List.range 24).map (· + 1) |>.find? fun s =>
    decide (s ≤ r ∧ s+2 < 2 * tau (Nat.gcd m (r-s)))).getD 0

def table := stages.map fun (a,p) =>
  (List.range (p-1)).map fun i => leastShift (a*p) (a*(i+1))

def exceptions := stages.flatMap fun (a,p) =>
  (List.range (p-1)).flatMap fun i =>
    let r := a*(i+1)
    let s := leastShift (a*p) r
    let d := Nat.gcd (a*p) (r-s)
    (List.range d).filterMap fun j =>
      let u := j+1
      let n := s+d*u
      if u ∣ d ∧ 24 < n ∧ n % (a*p) = r then some (n,s,tau (n-s)) else none

theorem base_table : table = [[1],[2,1],[2],[2,4,1,3],[4],[3,6],[3,6,2,5,1,4],
    [1,2,3,4,5,6,18,8,9,10],[4,8,12,3,20,24,2,6,10,1,5,9]] ∧
    exceptions =
      [(38,2,9),(84,4,10),(204,4,12),(48,3,6),(228,3,9)] := by decide +kernel


#print axioms candidate
#print axioms prior_iff
#print axioms distinct_classes
#print axioms totals
#print axioms excluded
#print axioms exact_filter
#print axioms files
#print axioms rule_file
#print axioms breakdown
#print axioms base_table
end FourPrime647
