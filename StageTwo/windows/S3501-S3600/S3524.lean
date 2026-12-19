import Direct300.Schedule

namespace Direct300.S3524

def slice : Slice := ⟨12621147689, 12624563407, 41019554202, 41031199211, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213483 := by decide +kernel

def plan : Schedule 12621147689 12624563407 41019554202 41031199211 :=
  .leaf slice bounds.1

end Direct300.S3524
