import Direct300.Schedule

namespace Direct300.S2541

def slice : Slice := ⟨9240144045, 9243610211, 29572509933, 29584154944, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216636 := by decide +kernel

def plan : Schedule 9240144045 9243610211 29572509933 29584154944 :=
  .leaf slice bounds.1

end Direct300.S2541
