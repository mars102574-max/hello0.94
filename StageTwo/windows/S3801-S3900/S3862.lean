import Direct300.Schedule

namespace Direct300.S3862

def slice : Slice := ⟨13773284265, 13776686112, 44955567389, 44967212398, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212616 := by decide +kernel

def plan : Schedule 13773284265 13776686112 44955567389 44967212398 :=
  .leaf slice bounds.1

end Direct300.S3862
