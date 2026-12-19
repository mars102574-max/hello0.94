import Direct300.Schedule

namespace Direct300.S3180

def slice : Slice := ⟨11443484514, 11446915921, 37013670956, 37025315965, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214463 := by decide +kernel

def plan : Schedule 11443484514 11446915921 37013670956 37025315965 :=
  .leaf slice bounds.1

end Direct300.S3180
