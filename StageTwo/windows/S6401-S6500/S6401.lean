import Direct300.Schedule

namespace Direct300.S6401

def slice : Slice := ⟨22306689830, 22310016794, 74520094479, 74531738430, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207936 := by decide +kernel

def plan : Schedule 22306689830 22310016794 74520094479 74531738430 :=
  .leaf slice bounds.1

end Direct300.S6401
