import Direct300.Schedule

namespace Direct300.S3953

def slice : Slice := ⟨14082693732, 14086092069, 46015263246, 46026908254, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212397 := by decide +kernel

def plan : Schedule 14082693732 14086092069 46015263246 46026908254 :=
  .leaf slice bounds.1

end Direct300.S3953
