import Direct300.Schedule

namespace Direct300.S2321

def slice : Slice := ⟨8476041122, 8479521516, 27010607859, 27022252868, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217525 := by decide +kernel

def plan : Schedule 8476041122 8479521516 27010607859 27022252868 :=
  .leaf slice bounds.1

end Direct300.S2321
