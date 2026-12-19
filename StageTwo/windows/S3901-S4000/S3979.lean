import Direct300.Schedule

namespace Direct300.S3979

def slice : Slice := ⟨14171038154, 14174435504, 46318033492, 46329678499, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212335 := by decide +kernel

def plan : Schedule 14171038154 14174435504 46318033492 46329678499 :=
  .leaf slice bounds.1

end Direct300.S3979
