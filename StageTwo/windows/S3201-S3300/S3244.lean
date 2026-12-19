import Direct300.Schedule

namespace Direct300.S3244

def slice : Slice := ⟨11662997994, 11666426347, 37758951559, 37770596570, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214273 := by decide +kernel

def plan : Schedule 11662997994 11666426347 37758951559 37770596570 :=
  .leaf slice bounds.1

end Direct300.S3244
