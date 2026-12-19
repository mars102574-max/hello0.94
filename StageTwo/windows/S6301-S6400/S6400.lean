import Direct300.Schedule

namespace Direct300.S6400

def slice : Slice := ⟨22303362844, 22306689830, 74508450529, 74520094479, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207937 := by decide +kernel

def plan : Schedule 22303362844 22306689830 74508450529 74520094479 :=
  .leaf slice bounds.1

end Direct300.S6400
