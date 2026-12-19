import Direct300.Schedule

namespace Direct300.S1401

def slice : Slice := ⟨5239988348, 5243550201, 16297199184, 16308844194, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222616 := by decide +kernel

def plan : Schedule 5239988348 5243550201 16297199184 16308844194 :=
  .leaf slice bounds.1

end Direct300.S1401
