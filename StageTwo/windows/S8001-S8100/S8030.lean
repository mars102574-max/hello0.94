import Direct300.Schedule

namespace Direct300.S8030

def slice : Slice := ⟨27698830742, 27702125272, 93488088063, 93499732014, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205909 := by decide +kernel

def plan : Schedule 27698830742 27702125272 93488088063 93499732014 :=
  .leaf slice bounds.1

end Direct300.S8030
