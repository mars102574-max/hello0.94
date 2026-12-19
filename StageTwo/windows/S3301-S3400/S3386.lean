import Direct300.Schedule

namespace Direct300.S3386

def slice : Slice := ⟨12149358710, 12152780513, 39412542901, 39424187910, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213863 := by decide +kernel

def plan : Schedule 12149358710 12152780513 39412542901 39424187910 :=
  .leaf slice bounds.1

end Direct300.S3386
