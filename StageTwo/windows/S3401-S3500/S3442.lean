import Direct300.Schedule

namespace Direct300.S3442

def slice : Slice := ⟨12340910694, 12344329996, 40064663427, 40076308436, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213707 := by decide +kernel

def plan : Schedule 12340910694 12344329996 40064663427 40076308436 :=
  .leaf slice bounds.1

end Direct300.S3442
