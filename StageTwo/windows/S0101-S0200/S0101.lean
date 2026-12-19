import Direct300.Schedule

namespace Direct300.S0101

def slice : Slice := ⟨429206189, 433369332, 1163977974, 1175933921, 11955947⟩

theorem bounds : slice.Valid ∧ slice.pages = 260197 := by decide +kernel

def plan : Schedule 429206189 433369332 1163977974 1175933921 :=
  .leaf slice bounds.1

end Direct300.S0101
