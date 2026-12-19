import Direct300.Schedule

namespace Direct300.S3590

def slice : Slice := ⟨12846493158, 12849906057, 41788124825, 41799769834, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213307 := by decide +kernel

def plan : Schedule 12846493158 12849906057 41788124825 41799769834 :=
  .leaf slice bounds.1

end Direct300.S3590
