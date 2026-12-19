import Direct300.Schedule

namespace Direct300.S3735

def slice : Slice := ⟨13340928351, 13344335249, 43476651191, 43488296199, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212932 := by decide +kernel

def plan : Schedule 13340928351 13344335249 43476651191 43488296199 :=
  .leaf slice bounds.1

end Direct300.S3735
