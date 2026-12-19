import Direct300.Schedule

namespace Direct300.S2609

def slice : Slice := ⟨9475704347, 9479166385, 30364370574, 30376015584, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216378 := by decide +kernel

def plan : Schedule 9475704347 9479166385 30364370574 30376015584 :=
  .leaf slice bounds.1

end Direct300.S2609
