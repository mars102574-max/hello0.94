import Direct300.Schedule

namespace Direct300.S4337

def slice : Slice := ⟨15384948428, 15388332864, 50486946867, 50498591875, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211528 := by decide +kernel

def plan : Schedule 15384948428 15388332864 50486946867 50498591875 :=
  .leaf slice bounds.1

end Direct300.S4337
