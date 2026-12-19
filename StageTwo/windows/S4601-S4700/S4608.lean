import Direct300.Schedule

namespace Direct300.S4608

def slice : Slice := ⟨16300825631, 16304200733, 53642493194, 53654137145, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210944 := by decide +kernel

def plan : Schedule 16300825631 16304200733 53642493194 53654137145 :=
  .leaf slice bounds.1

end Direct300.S4608
