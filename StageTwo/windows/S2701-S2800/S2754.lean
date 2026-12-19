import Direct300.Schedule

namespace Direct300.S2754

def slice : Slice := ⟨9977087295, 9980540909, 32052896941, 32064541952, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215851 := by decide +kernel

def plan : Schedule 9977087295 9980540909 32052896941 32064541952 :=
  .leaf slice bounds.1

end Direct300.S2754
