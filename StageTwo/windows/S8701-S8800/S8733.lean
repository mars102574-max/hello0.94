import Direct300.Schedule

namespace Direct300.S8733

def slice : Slice := ⟨30010663024, 30013945704, 101673784496, 101685428443, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205168 := by decide +kernel

def plan : Schedule 30010663024 30013945704 101673784496 101685428443 :=
  .leaf slice bounds.1

end Direct300.S8733
