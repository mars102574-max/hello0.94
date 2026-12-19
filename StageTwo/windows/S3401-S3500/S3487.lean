import Direct300.Schedule

namespace Direct300.S3487

def slice : Slice := ⟨12494735662, 12498152986, 40588688854, 40600333863, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213583 := by decide +kernel

def plan : Schedule 12494735662 12498152986 40588688854 40600333863 :=
  .leaf slice bounds.1

end Direct300.S3487
