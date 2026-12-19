import Direct300.Schedule

namespace Direct300.S2604

def slice : Slice := ⟨9458393260, 9461855598, 30306145526, 30317790537, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216397 := by decide +kernel

def plan : Schedule 9458393260 9461855598 30306145526 30317790537 :=
  .leaf slice bounds.1

end Direct300.S2604
