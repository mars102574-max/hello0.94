import Direct300.Schedule

namespace Direct300.S3768

def slice : Slice := ⟨13453334677, 13456740245, 43860936502, 43872581511, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212848 := by decide +kernel

def plan : Schedule 13453334677 13456740245 43860936502 43872581511 :=
  .leaf slice bounds.1

end Direct300.S3768
