import Direct300.Schedule

namespace Direct300.S3801

def slice : Slice := ⟨13565697305, 13569101555, 44245221812, 44256866821, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212766 := by decide +kernel

def plan : Schedule 13565697305 13569101555 44245221812 44256866821 :=
  .leaf slice bounds.1

end Direct300.S3801
