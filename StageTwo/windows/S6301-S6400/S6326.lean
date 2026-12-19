import Direct300.Schedule

namespace Direct300.S6326

def slice : Slice := ⟨22057102987, 22060431654, 73646798275, 73658442226, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208042 := by decide +kernel

def plan : Schedule 22057102987 22060431654 73646798275 73658442226 :=
  .leaf slice bounds.1

end Direct300.S6326
