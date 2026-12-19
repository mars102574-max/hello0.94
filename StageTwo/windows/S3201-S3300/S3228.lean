import Direct300.Schedule

namespace Direct300.S3228

def slice : Slice := ⟨11608137921, 11611567031, 37572631410, 37584276418, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214320 := by decide +kernel

def plan : Schedule 11608137921 11611567031 37572631410 37584276418 :=
  .leaf slice bounds.1

end Direct300.S3228
