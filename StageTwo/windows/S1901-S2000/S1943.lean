import Direct300.Schedule

namespace Direct300.S1943

def slice : Slice := ⟨7155268390, 7158777049, 22608794293, 22620439304, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219292 := by decide +kernel

def plan : Schedule 7155268390 7158777049 22608794293 22620439304 :=
  .leaf slice bounds.1

end Direct300.S1943
