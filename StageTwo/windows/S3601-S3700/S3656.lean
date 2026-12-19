import Direct300.Schedule

namespace Direct300.S3656

def slice : Slice := ⟨13071654384, 13075064520, 42556695445, 42568340457, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213134 := by decide +kernel

def plan : Schedule 13071654384 13075064520 42556695445 42568340457 :=
  .leaf slice bounds.1

end Direct300.S3656
