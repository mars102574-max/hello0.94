import Direct300.Schedule

namespace Direct300.S6399

def slice : Slice := ⟨22300035836, 22303362844, 74496806582, 74508450529, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207938 := by decide +kernel

def plan : Schedule 22300035836 22303362844 74496806582 74508450529 :=
  .leaf slice bounds.1

end Direct300.S6399
