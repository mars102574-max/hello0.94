import Direct300.Schedule

namespace Direct300.S2558

def slice : Slice := ⟨9299060503, 9302525626, 29770475092, 29782120103, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216571 := by decide +kernel

def plan : Schedule 9299060503 9302525626 29770475092 29782120103 :=
  .leaf slice bounds.1

end Direct300.S2558
