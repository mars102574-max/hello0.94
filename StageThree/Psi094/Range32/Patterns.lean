import Psi094.Range32.Bank
import Psi094.Range32.Sound

namespace Psi094.Range32
theorem bank_correct : bank = Data.ps.map stamp := by
  simp only [bank,Data.ps,List.map_append,same_sound ok00,same_sound ok01,same_sound ok02,same_sound ok03,same_sound ok04,same_sound ok05,same_sound ok06,same_sound ok07,same_sound ok08,same_sound ok09,same_sound ok10,same_sound ok11,same_sound ok12]

#print axioms bank_correct
end Psi094.Range32
