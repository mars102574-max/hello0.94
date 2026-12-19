import Direct300.Schedule

namespace Direct300.S2474

def slice : Slice := ⟨9007769294, 9011239646, 28792294300, 28803939311, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216897 := by decide +kernel

def plan : Schedule 9007769294 9011239646 28792294300 28803939311 :=
  .leaf slice bounds.1

end Direct300.S2474
