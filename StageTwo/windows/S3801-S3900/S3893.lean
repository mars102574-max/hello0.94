import Direct300.Schedule

namespace Direct300.S3893

def slice : Slice := ⟨13878723410, 13882124052, 45316562679, 45328207690, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212541 := by decide +kernel

def plan : Schedule 13878723410 13882124052 45316562679 45328207690 :=
  .leaf slice bounds.1

end Direct300.S3893
