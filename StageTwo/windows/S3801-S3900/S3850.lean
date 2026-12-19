import Direct300.Schedule

namespace Direct300.S3850

def slice : Slice := ⟨13732459050, 13735861367, 44815827274, 44827472285, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212645 := by decide +kernel

def plan : Schedule 13732459050 13735861367 44815827274 44827472285 :=
  .leaf slice bounds.1

end Direct300.S3850
