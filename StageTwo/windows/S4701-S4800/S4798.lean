import Direct300.Schedule

namespace Direct300.S4798

def slice : Slice := ⟨16941524593, 16944893703, 55854843584, 55866487532, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210570 := by decide +kernel

def plan : Schedule 16941524593 16944893703 55854843584 55866487532 :=
  .leaf slice bounds.1

end Direct300.S4798
