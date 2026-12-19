import Direct300.Schedule

namespace Direct300.S1590

def slice : Slice := ⟨5911181055, 5914722138, 18498105967, 18509750976, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221318 := by decide +kernel

def plan : Schedule 5911181055 5914722138 18498105967 18509750976 :=
  .leaf slice bounds.1

end Direct300.S1590
