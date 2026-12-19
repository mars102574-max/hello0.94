import Direct300.Schedule

namespace Direct300.S3769

def slice : Slice := ⟨13456740245, 13460145773, 43872581511, 43884226520, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212846 := by decide +kernel

def plan : Schedule 13456740245 13460145773 43872581511 43884226520 :=
  .leaf slice bounds.1

end Direct300.S3769
