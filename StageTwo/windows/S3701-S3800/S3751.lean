import Direct300.Schedule

namespace Direct300.S3751

def slice : Slice := ⟨13395433871, 13398840123, 43662971340, 43674616351, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212891 := by decide +kernel

def plan : Schedule 13395433871 13398840123 43662971340 43674616351 :=
  .leaf slice bounds.1

end Direct300.S3751
