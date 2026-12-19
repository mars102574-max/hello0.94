import Direct300.Schedule

namespace Direct300.S8065

def slice : Slice := ⟨27814128804, 27817422717, 93895626293, 93907270239, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205870 := by decide +kernel

def plan : Schedule 27814128804 27817422717 93895626293 93907270239 :=
  .leaf slice bounds.1

end Direct300.S8065
