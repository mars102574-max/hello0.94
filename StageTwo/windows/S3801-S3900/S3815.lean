import Direct300.Schedule

namespace Direct300.S3815

def slice : Slice := ⟨13613353198, 13616756893, 44408251944, 44419896954, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212731 := by decide +kernel

def plan : Schedule 13613353198 13616756893 44408251944 44419896954 :=
  .leaf slice bounds.1

end Direct300.S3815
