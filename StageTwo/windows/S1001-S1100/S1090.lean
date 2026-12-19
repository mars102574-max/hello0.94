import Direct300.Schedule

namespace Direct300.S1090

def slice : Slice := ⟨4126430672, 4130030385, 12676957391, 12688589362, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 224983 := by decide +kernel

def plan : Schedule 4126430672 4130030385 12676957391 12688589362 :=
  .leaf slice bounds.1

end Direct300.S1090
