import Direct300.Schedule

namespace Direct300.S3089

def slice : Slice := ⟨11131022372, 11134458240, 35953975098, 35965620110, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214742 := by decide +kernel

def plan : Schedule 11131022372 11134458240 35953975098 35965620110 :=
  .leaf slice bounds.1

end Direct300.S3089
