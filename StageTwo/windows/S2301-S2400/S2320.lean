import Direct300.Schedule

namespace Direct300.S2320

def slice : Slice := ⟨8472560660, 8476041122, 26998962848, 27010607859, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217529 := by decide +kernel

def plan : Schedule 8472560660 8476041122 26998962848 27010607859 :=
  .leaf slice bounds.1

end Direct300.S2320
