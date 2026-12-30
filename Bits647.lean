import Data647
namespace FourPrime647
set_option maxHeartbeats 30000000
set_option maxRecDepth 32000
def ones := (1 <<< 215441 : Nat) - 1
def period (h : Nat) := ones / ((1 <<< h)-1)
def stripe (s h : Nat) := period h <<< (s%h)
def cross : List Row → Nat
  | [] => 0
  | w :: ws => stripe w.s w.h ||| cross ws

def pack (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | r :: rs => (1 <<< f r) ||| pack f rs

def slot (r : Nat) := 667 * pairs.idxOf (r%17,r%19) + 29*(r%23)+r%29
def okSlot (r : Nat) := r < 215441 && pairs.idxOf (r%17,r%19) < 41
def B := pack id live

theorem coverage : (cross rows ^^^ ones) = B := by decide +kernel
theorem origin : pack slot prior = mask ∧ prior.all okSlot = true := by decide +kernel

def inc : List Nat → Bool
  | a :: b :: l => a < b && inc (b :: l)
  | _ => true
theorem sizes : live.length = 4374 ∧ removed.length = 57 ∧ prior.length = 4431 ∧
    inc live = true ∧ inc removed = true := by decide +kernel
def csvNat (n : Nat) := (toString n).toList ++ ['\n']
theorem csv : (include_str "survivors.csv").toList =
    "n_mod_215441\n".toList ++ live.flatMap csvNat := by decide +kernel
end FourPrime647
