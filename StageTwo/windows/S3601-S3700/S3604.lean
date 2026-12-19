import Direct300.Schedule

namespace Direct300.S3604

def slice : Slice := ⟨12894269902, 12897682210, 41951154956, 41962799965, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213270 := by decide +kernel

def plan : Schedule 12894269902 12897682210 41951154956 41962799965 :=
  .leaf slice bounds.1

end Direct300.S3604
