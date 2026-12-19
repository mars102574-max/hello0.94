import Direct300.Schedule

namespace Direct300.S3000

def slice : Slice := ⟨10825028630, 10828469000, 34917569261, 34929214270, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215024 := by decide +kernel

def plan : Schedule 10825028630 10828469000 34917569261 34929214270 :=
  .leaf slice bounds.1

end Direct300.S3000
