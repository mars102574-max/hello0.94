import Direct300.Schedule

namespace Direct300.S4124

def slice : Slice := ⟨14663264321, 14666656295, 48006559859, 48018204870, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211999 := by decide +kernel

def plan : Schedule 14663264321 14666656295 48006559859 48018204870 :=
  .leaf slice bounds.1

end Direct300.S4124
