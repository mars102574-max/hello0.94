import Direct300.Schedule

namespace Direct300.S3634

def slice : Slice := ⟨12996620887, 13000031938, 42300505237, 42312150248, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213191 := by decide +kernel

def plan : Schedule 12996620887 13000031938 42300505237 42312150248 :=
  .leaf slice bounds.1

end Direct300.S3634
