import Direct300.Schedule

namespace Direct300.S4791

def slice : Slice := ⟨16917939956, 16921309283, 55773335937, 55784979887, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210583 := by decide +kernel

def plan : Schedule 16917939956 16921309283 55773335937 55784979887 :=
  .leaf slice bounds.1

end Direct300.S4791
