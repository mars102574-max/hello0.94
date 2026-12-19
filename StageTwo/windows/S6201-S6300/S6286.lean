import Direct300.Schedule

namespace Direct300.S6286

def slice : Slice := ⟨21923937541, 21927267125, 73181040299, 73192684250, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208099 := by decide +kernel

def plan : Schedule 21923937541 21927267125 73181040299 73192684250 :=
  .leaf slice bounds.1

end Direct300.S6286
